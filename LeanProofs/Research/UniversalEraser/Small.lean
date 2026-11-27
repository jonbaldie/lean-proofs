import LeanProofs.Research.UniversalEraser.Relabel
import LeanProofs.Research.UniversalEraser.Separation
import LeanProofs.Research.UniversalEraser.Finite

set_option Elab.async false

namespace LeanProofs.Research.UniversalEraser

open LeanProofs.Results.EraserFork LeanProofs.Research.ProtectedEraser

private def gapOK (limit : Nat) (g : Word) : Bool :=
  g.length > limit || reaches g []

/-- Enumerate the first survivor, leaving long gaps and the optional suffix unchecked. -/
private def possible (limit : Nat) (closed : Bool) (s : Word) : Word → Bool
  | [] => !closed || gapOK limit s
  | x :: t => (List.range s.length).any fun i =>
    s[i]? == some x && gapOK limit (s.take i) && possible limit closed (s.drop (i+1)) t

private theorem possible_of_run {s t : Word} (limit : Nat) (closed : Bool) (h : GapRun s t) :
    possible limit closed s t := by
  induction h with
  | nil erase => simp [possible, gapOK, reaches_iff.mpr erase]
  | @cons g rest t x he run ih =>
    apply List.any_eq_true.mpr
    refine ⟨g.length, List.mem_range.mpr (by simp), ?_⟩
    simp [gapOK, reaches_iff.mpr he, ih]

private theorem possible_prefix {s t post : Word} (limit : Nat) (h : GapRun s t) :
    possible limit false (s ++ post) t := by
  induction h with
  | nil => simp [possible]
  | @cons g rest t x he run ih =>
    apply List.any_eq_true.mpr
    refine ⟨g.length, List.mem_range.mpr (by simp), ?_⟩
    simp [List.append_assoc, gapOK, reaches_iff.mpr he, ih]

private def startBlocks : List Word := [
  [.a,.b,.a,.b,.a,.c], [.a,.c,.a,.c,.a,.b], [.b,.a,.b,.a,.b,.c],
  [.b,.c,.b,.c,.b,.a], [.c,.a,.c,.a,.c,.b], [.c,.b,.c,.b,.c,.a]]

private def extensions (prev : Letter) : Nat → List Word
  | 0 => [[]]
  | k+1 => ([.a,.b,.c] : Word).flatMap fun x =>
    if x == prev then [] else (extensions x k).map (x :: ·)

private theorem mem_extensions {p : Letter} {w : Word} {k : Nat} (h : AdjFrom (some p) w)
    (len : w.length = k) : w ∈ extensions p k := by
  induction w generalizing p k with
  | nil => subst k; simp [extensions]
  | cons x w ih =>
    subst k
    apply List.mem_flatMap.mpr
    refine ⟨x, by cases x <;> decide, ?_⟩
    have ne : x ≠ p := by rintro rfl; simp [AdjFrom] at h
    simp only [beq_iff_eq, ne, ↓reduceIte, List.mem_map]
    exact ⟨w, ih h.2 rfl, rfl⟩

private def halfWords (k : Nat) : List Word :=
  startBlocks.flatMap fun b => (extensions (b.getLast?.getD .a) k).map (b ++ ·)

def FirstBlock (s : Word) := ∃ x y t : Letter,
  s.take 6 = [x,y,x,y,x,t] ∧ x ≠ y ∧ x ≠ t ∧ y ≠ t

private theorem half_mem {s : Word} {k : Nat} (ha : AdjFrom none s) (start : FirstBlock s)
    (hk : 6+k ≤ s.length) : s.take (6+k) ∈ halfWords k := by
  obtain ⟨x,y,t,hs,xy,xt,yt⟩ := start
  let b : Word := [x,y,x,y,x,t]
  have hb : b ∈ startBlocks := by
    cases x <;> cases y <;> cases t <;> first | contradiction | decide
  let v := (s.drop 6).take k
  have eq : s = b ++ s.drop 6 := by simp [b, ←hs]
  have mem : v ∈ extensions t k := by
    apply mem_extensions
    · have ha' : AdjFrom none (b ++ s.drop 6) := eq ▸ ha
      have hrest : AdjFrom (some t) (s.drop 6) := ha'.2.2.2.2.2.2
      have adj_take (p : Option Letter) (w : Word) (k : Nat) (hw : AdjFrom p w) :
          AdjFrom p (w.take k) := by
        induction w generalizing p k with
        | nil => simp [AdjFrom]
        | cons z w ih =>
          cases k with
          | zero => simp [AdjFrom]
          | succ k => exact ⟨hw.1, ih _ _ hw.2⟩
      exact adj_take _ _ _ hrest
    · simp [v]; omega
  have eqhalf : s.take (6+k) = b ++ v := by
    conv => lhs; rw [eq]
    simp [b, v, Nat.add_comm 6 k, List.take_succ_cons]
  rw [eqhalf]
  apply List.mem_flatMap.mpr
  exact ⟨b,hb, List.mem_map.mpr ⟨v,mem,rfl⟩⟩

private theorem possible_pair_of_top {s : Word} (ha : AdjFrom none s) (hc : TopCovers s 4)
    (hl : s.length = 24) (limit : Nat) (t : Word) (len : t.length = 2) :
    possible limit false (s.take 12) t := by
  obtain ⟨i, hEnd, bound⟩ := open_endpoint_before (t := t) (k := 1) ha hc
    (List.length_pos_iff.mp (by omega)) (by decide) (by omega)
  have hi : i < 12 := by omega
  obtain ⟨pre, post, ts, x, rfl, rfl, rfl, keep⟩ := hEnd
  have cut : (pre ++ x :: post).take 12 =
      (pre ++ [x]) ++ post.take (12-(pre.length+1)) := by
    have eq : pre ++ x :: post = (pre ++ [x]) ++ post := by simp
    rw [eq, List.take_append, List.take_of_length_le (by simp; omega)]
    simp
  rw [cut]
  apply possible_prefix
  apply steps_iff_gapRun.mp
  simpa using Steps.context [] [x] keep

/-- Each certificate selects a target and a cutoff above which every gap is allowed. -/
private def tests3 : List (Nat × Word) := [
  (4, [.c,.c,.c]), (4, [.b,.b,.b]), (4, [.c,.b,.b]), (4, [.b,.b,.a]), (4, [.c,.b,.a])]

/-- One hexadecimal digit per right half, least significant digit first. It indexes tests3. -/
private def rows3 : List Nat := [
  0x402220221011101000000000000000000000000000000000,
  0x020222020101110100000000000000000000000000000000,
  0x301110111011101000000000000000000000000000000000,
  0x331001101110011100000000000000000000000000000000,
  0x331001101110011100000000000000000000000000000000,
  0x030111010101110100000000000000000000000000000000,
  0x301110111011101000000000000000000000000000000000,
  0x331001101110011100000000000000000000000000000000]

private def left3 : List Word := [
  [.a,.b,.a,.b,.a,.c,.a,.b,.a],
  [.a,.b,.a,.b,.a,.c,.a,.b,.c],
  [.a,.b,.a,.b,.a,.c,.a,.c,.a],
  [.a,.b,.a,.b,.a,.c,.a,.c,.b],
  [.a,.b,.a,.b,.a,.c,.b,.a,.b],
  [.a,.b,.a,.b,.a,.c,.b,.a,.c],
  [.a,.b,.a,.b,.a,.c,.b,.c,.a],
  [.a,.b,.a,.b,.a,.c,.b,.c,.b]]

/-- The twelve-letter halves that can still contain an open embedding of every pair. -/
private def pairHalves : List Word := [
  [.a,.b,.a,.b,.a,.c,.a,.b,.a,.c,.b,.c],
  [.a,.b,.a,.b,.a,.c,.a,.c,.a,.c,.a,.b],
  [.a,.b,.a,.b,.a,.c,.a,.c,.a,.c,.b,.a],
  [.a,.b,.a,.b,.a,.c,.a,.c,.a,.c,.b,.c],
  [.a,.b,.a,.b,.a,.c,.b,.c,.b,.c,.a,.b],
  [.a,.c,.a,.c,.a,.b,.a,.b,.a,.b,.a,.c],
  [.a,.c,.a,.c,.a,.b,.a,.b,.a,.b,.c,.a],
  [.a,.c,.a,.c,.a,.b,.a,.b,.a,.b,.c,.b],
  [.a,.c,.a,.c,.a,.b,.a,.c,.a,.b,.c,.b],
  [.a,.c,.a,.c,.a,.b,.c,.b,.c,.b,.a,.c],
  [.b,.a,.b,.a,.b,.c,.a,.c,.a,.c,.b,.a],
  [.b,.a,.b,.a,.b,.c,.b,.a,.b,.c,.a,.c],
  [.b,.a,.b,.a,.b,.c,.b,.c,.b,.c,.a,.b],
  [.b,.a,.b,.a,.b,.c,.b,.c,.b,.c,.a,.c],
  [.b,.a,.b,.a,.b,.c,.b,.c,.b,.c,.b,.a],
  [.b,.c,.b,.c,.b,.a,.b,.a,.b,.a,.b,.c],
  [.b,.c,.b,.c,.b,.a,.b,.a,.b,.a,.c,.a],
  [.b,.c,.b,.c,.b,.a,.b,.a,.b,.a,.c,.b],
  [.b,.c,.b,.c,.b,.a,.b,.c,.b,.a,.c,.a],
  [.b,.c,.b,.c,.b,.a,.c,.a,.c,.a,.b,.c],
  [.c,.a,.c,.a,.c,.b,.a,.b,.a,.b,.c,.a],
  [.c,.a,.c,.a,.c,.b,.c,.a,.c,.b,.a,.b],
  [.c,.a,.c,.a,.c,.b,.c,.b,.c,.b,.a,.b],
  [.c,.a,.c,.a,.c,.b,.c,.b,.c,.b,.a,.c],
  [.c,.a,.c,.a,.c,.b,.c,.b,.c,.b,.c,.a],
  [.c,.b,.c,.b,.c,.a,.b,.a,.b,.a,.c,.b],
  [.c,.b,.c,.b,.c,.a,.c,.a,.c,.a,.b,.a],
  [.c,.b,.c,.b,.c,.a,.c,.a,.c,.a,.b,.c],
  [.c,.b,.c,.b,.c,.a,.c,.a,.c,.a,.c,.b],
  [.c,.b,.c,.b,.c,.a,.c,.b,.c,.a,.b,.a]]

private def tests4 : List (Nat × Word) := [
  (4, [.c,.c,.c,.c]), (4, [.b,.b,.b,.b]), (4, [.c,.b,.a,.a]), (4, [.c,.b,.b,.a]), (4, [.b,.b,.c,.a]), (4, [.c,.c,.c,.a]), (4, [.c,.b,.b,.b]), (5, [.b,.c,.c,.c]), (5, [.b,.b,.b,.a]), (5, [.c,.b,.b,.c]), (6, [.b,.b,.b,.a]), (6, [.c,.a,.a,.a]), (7, [.c,.c,.c,.b]), (7, [.c,.a,.a,.a]), (10, [.c,.a,.a,.b])]

private def rows4 : List Nat := [
  0x310312063205700000000770000000,
  0x101101100104040000000001000000,
  0x011010bc8000a00000000110000000,
  0x310112011205d000000009e0000000,
  0x101101100104040000000001000000]

private def left4 : List Word := [
  [.a,.b,.a,.b,.a,.c,.a,.b,.a,.c,.b,.c],
  [.a,.b,.a,.b,.a,.c,.a,.c,.a,.c,.a,.b],
  [.a,.b,.a,.b,.a,.c,.a,.c,.a,.c,.b,.a],
  [.a,.b,.a,.b,.a,.c,.a,.c,.a,.c,.b,.c],
  [.a,.b,.a,.b,.a,.c,.b,.c,.b,.c,.a,.b]]

private def joinsRejected (n : Nat) (tests : List (Nat × Word)) (rows : List Nat)
    (left right : List Word) : Bool :=
  left.zipIdx.all fun (u,i) => right.zipIdx.all fun (v,j) =>
    u.getLast? == v.getLast? ||
    let index := (rows[i]?.getD 0 >>> (4*j)) % 16
    let (limit,t) := tests[index]?.getD (0,[])
    t.length == n && !possible limit true (u ++ v.reverse) t

private theorem indexed {a : α} {xs : List α} (h : a ∈ xs) : ∃ i, (a,i) ∈ xs.zipIdx := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)⟩

private theorem join_excluded {s : Word} {n m : Nat} {left right : List Word}
    {tests : List (Nat × Word)} {rows : List Nat}
    (ha : AdjFrom none s) (hc : TopCovers s n) (hl : s.length = m+m) (hm : 0 < m)
    (hu : s.take m ∈ left) (hv : s.reverse.take m ∈ right)
    (checked : joinsRejected n tests rows left right) : False := by
  let u := s.take m
  let v := s.reverse.take m
  have decomp : s = u ++ v.reverse := by
    simp [u,v,List.take_reverse,show s.length - m = m by omega]
  have ue : u ≠ [] := List.length_pos_iff.mp (by simp [u]; omega)
  have ve : v ≠ [] := List.length_pos_iff.mp (by simp [v]; omega)
  have noPair : u.getLast? ≠ v.getLast? := by
    intro eq
    obtain ⟨before,x,hu'⟩ := (List.eq_nil_or_concat u).resolve_left ue
    obtain ⟨after,y,hv'⟩ := (List.eq_nil_or_concat v).resolve_left ve
    rw [List.concat_eq_append] at hu' hv'
    obtain rfl : x = y := by simpa [hu',hv'] using eq
    apply adj_no_pair before after.reverse x
    have h := decomp ▸ ha
    simpa [hu',hv',List.append_assoc] using h
  obtain ⟨i, hi⟩ := indexed hu
  obtain ⟨j, hj⟩ := indexed hv
  have bad := List.all_eq_true.mp (List.all_eq_true.mp checked (u,i) hi) (v,j) hj
  let test := tests[(rows[i]?.getD 0 >>> (4*j)) % 16]?.getD (0,[])
  change (u.getLast? == v.getLast? || (test.2.length == n && !possible test.1 true (u ++ v.reverse) test.2)) = true at bad
  simp only [Bool.or_eq_true, beq_iff_eq, noPair, false_or, Bool.and_eq_true, Bool.not_eq_true',
    ←decomp] at bad
  have yes := possible_of_run test.1 true (steps_iff_gapRun.mp (hc test.2 bad.1))
  exact Bool.noConfusion (yes.symm.trans bad.2)

private theorem normalize {s : Word} {n : Nat} (ha : AdjFrom none s) (hc : TopCovers s n)
    (start : FirstBlock s) (finish : FirstBlock s.reverse) :
    ∃ w : Word, AdjFrom none w ∧ TopCovers w n ∧ w.length = s.length ∧
      w.take 6 = [.a,.b,.a,.b,.a,.c] ∧ FirstBlock w.reverse := by
  obtain ⟨x,y,z, hs, xy,xz,yz⟩ := start
  let f (l : Letter) : Letter := if l = x then .a else if l = y then .b else .c
  let g : Letter → Letter := fun l => match l with | .a => x | .b => y | .c => z
  have fg (l : Letter) : f (g l) = l := by cases l <;> simp [f,g,xy.symm,xz.symm,yz.symm]
  have gf (l : Letter) : g (f l) = l := by
    cases x <;> cases y <;> cases z <;> cases l <;> first | contradiction | rfl
  have inj (l r : Letter) (e : f l = f r) : l = r := by simpa [gf] using congrArg g e
  refine ⟨s.map f, map_adj f inj s none ha, ?_, by simp, ?_, ?_⟩
  · exact (topCovers_map_iff f (fun {_ _} => inj _ _) (fun l => ⟨g l,fg l⟩)).mpr hc
  · rw [←List.map_take, hs]
    simp [f,xy.symm,xz.symm,yz.symm]
  · obtain ⟨l,r,u,he,ab,ac,bc⟩ := finish
    refine ⟨f l, f r, f u, ?_, fun e => ab (inj _ _ e), fun e => ac (inj _ _ e),
      fun e => bc (inj _ _ e)⟩
    rw [←List.map_reverse, ←List.map_take, he]
    simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem three_check : joinsRejected 3 tests3 rows3 left3 (halfWords 3) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem four_check : joinsRejected 4 tests4 rows4 left4 pairHalves := by decide +kernel

/-- A byte encodes 9 times the gap cutoff plus the index of a missing pair. Each row
    corresponds to one starting block followed by six protected letters. -/
private def pairRows : List Nat := [
  0x2a3a28002c28472c3a2c282c2c2c442c2a2c2a292c283a292a33284a2c285c26472c282c2c28462c000028002c2c472c2c2c442c2c2b2b2b00322b322c2c4426,
  0x273e002c43282828282828423e28282c2730492c5b252828272827273e282828282828462928282828282546003432294328282c432828282828284300000029,
  0x240000002c2c472c242c472c242c452c2a2c2a2a2c2c412c2a2f002f2c2c4126242c362c2c2c412c24002b36242c472c242c36262c2b2b26244d2b34242c5c26,
  0x245d24242e254b2c24252424243e2424243f24243e25002c243f2424243e242c2445242433002f262445242424262424243f2424243f242c243f242400000026,
  0x24000000432828282428284224282843272e2e0040252828272827274028282824282536292528282428255b244f322924282836402828282428284324003629,
  0x244224242e2530002425242424422424243f242400250000243f24242428243f245d24244e282f26243a242424262424243f24242428243a243f242400283a26]

private def canonical : Word := [.a,.b,.a,.b,.a,.c]

private theorem canonical_block {s : Word} (h : s.take 6 = canonical) : FirstBlock s :=
  ⟨.a,.b,.c,h,by decide,by decide,by decide⟩

private theorem left3_mem {s : Word} (ha : AdjFrom none s) (hl : s.length = 18)
    (h : s.take 6 = canonical) : s.take 9 ∈ left3 := by
  have checked : (halfWords 3).all (fun w => w.take 6 != canonical || left3.contains w) := by decide
  have narrow := List.all_eq_true.mp checked (s.take 9) (half_mem ha (canonical_block h) (by omega))
  simpa [List.take_take, h] using narrow

private def halfCheck : Bool :=
  (halfWords 6).zipIdx.all fun (w,i) =>
    let byte := (pairRows[i / 64]?.getD 0 >>> (8*(i%64))) % 256
    let t := (targets 2)[byte % 9]?.getD []
    pairHalves.contains w || (t.length == 2 && !possible (byte/9) false w t)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked_halves : halfCheck := by decide +kernel

private theorem right4_mem {s : Word} (ha : AdjFrom none s) (hc : TopCovers s 4)
    (hl : s.length = 24) (start : FirstBlock s) : s.take 12 ∈ pairHalves := by
  have member := half_mem (k := 6) ha start (by omega)
  obtain ⟨i,hi⟩ := indexed member
  have checked := List.all_eq_true.mp checked_halves (_,i) hi
  let byte := (pairRows[i / 64]?.getD 0 >>> (8*(i%64))) % 256
  let t := (targets 2)[byte % 9]?.getD []
  change (pairHalves.contains (s.take 12) || (t.length == 2 && !possible (byte/9) false (s.take 12) t)) = true at checked
  simp only [Bool.or_eq_true,List.contains_iff_mem, Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at checked
  rcases checked with done | ⟨hlen,miss⟩
  · exact done
  · exact False.elim (Bool.noConfusion ((possible_pair_of_top ha hc hl (byte/9) t hlen).symm.trans miss))

private theorem left4_mem {s : Word} (ha : AdjFrom none s) (hc : TopCovers s 4)
    (hl : s.length = 24) (h : s.take 6 = canonical) : s.take 12 ∈ left4 := by
  have checked : pairHalves.all (fun w => w.take 6 != canonical || left4.contains w) := by decide
  have narrow := List.all_eq_true.mp checked _ (right4_mem ha hc hl (canonical_block h))
  simpa [List.take_take, h] using narrow

theorem exclude_eighteen {s : Word} (ha : AdjFrom none s) (hc : TopCovers s 3)
    (hl : s.length = 18) (start : FirstBlock s) (finish : FirstBlock s.reverse) : False := by
  obtain ⟨w,wa,wc,wlen,first,last⟩ := normalize ha hc start finish
  have len := wlen.trans hl
  exact join_excluded (m := 9) wa wc len (by decide)
    (left3_mem wa len first)
    (half_mem (k := 3) (protected_reverse wa) last (by simp [len]))
    three_check

theorem exclude_twentyfour {s : Word} (ha : AdjFrom none s) (hc : TopCovers s 4)
    (hl : s.length = 24) (start : FirstBlock s) (finish : FirstBlock s.reverse) : False := by
  obtain ⟨w,wa,wc,wlen,first,last⟩ := normalize ha hc start finish
  have len := wlen.trans hl
  exact join_excluded (m := 12) wa wc len (by decide)
    (left4_mem wa wc len first)
    (right4_mem (protected_reverse wa) (topCovers_reverse wc) (by simpa using len) last)
    four_check

end LeanProofs.Research.UniversalEraser
