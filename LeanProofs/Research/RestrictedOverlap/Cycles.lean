import LeanProofs.Research.RestrictedOverlap.Basic

namespace RestrictedOverlap

/-- A walk lists the source of each edge. The terminal vertex is separate. -/
inductive Walk (E : α → α → Prop) : α → List α → α → Prop
  | nil (z) : Walk E z [] z
  | cons {x y xs z} : E x y → Walk E y xs z → Walk E x (x::xs) z

private theorem Walk.append (h : Walk E x l y) (k : Walk E y r z) :
    Walk E x (l++r) z := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

private theorem Walk.cut {xs ys : List α} (h : Walk E u (xs ++ x::ys) z) :
    Walk E u xs x ∧ Walk E x (x::ys) z := by
  induction xs generalizing u with
  | nil => cases h with | cons e r => exact ⟨.nil _, .cons e r⟩
  | cons a xs ih =>
    cases h with
    | cons e r =>
      obtain ⟨l,r⟩ := ih r
      exact ⟨.cons e l,r⟩

private theorem split_duplicate {l : List α} (h : ¬l.Nodup) :
    ∃ p x m s, l = p ++ x :: (m ++ x :: s) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a ∈ l
    · obtain ⟨m,s,eq,_⟩ := List.eq_append_cons_of_mem ha
      exact ⟨[],a,m,s,by simp [eq]⟩
    · obtain ⟨p,x,m,s,rfl⟩ := ih (by simpa [List.nodup_cons,ha] using h)
      exact ⟨a::p,x,m,s,rfl⟩

/-- Splitting at repeated vertices proves the cycle-mean bound without dividing. -/
private theorem bound_closed {E : α → α → Prop} (f : α → Bool) (u v : Nat)
    (base : ∀ x l, Walk E x l x → l.Nodup → l.countP f * v ≤ u * l.length)
    (x : α) (l : List α) (h : Walk E x l x) : l.countP f * v ≤ u * l.length := by
  by_cases simple : l.Nodup
  · exact base x l h simple
  obtain ⟨p,a,m,s,eq⟩ := split_duplicate simple
  subst l
  obtain ⟨pre,rest⟩ := h.cut (xs := p)
  obtain ⟨loop,tail⟩ := rest.cut (xs := a::m)
  have inner := bound_closed f u v base a (a::m) loop
  have outer := bound_closed f u v base x (p++a::s) (pre.append tail)
  simp only [List.countP_append,List.countP_cons,List.length_append,List.length_cons,
    Nat.add_mul,Nat.mul_add,Nat.mul_succ] at *
  omega
termination_by l.length
decreasing_by all_goals simp_all <;> omega

private abbrev State := Word 2
private def bit (x : State) (j : Nat) := decide (x[j]?.getD 0 = 1)

/-- Consecutive b-bit windows agree on the shared bits and respect the forbidden distances. -/
def memoryEdge (D : List Nat) (b : Nat) (x y : Word 2) :=
  x.length = b ∧ (∀ j, j+1 < b → bit x (j+1) = bit y j) ∧
    ∀ d ∈ D, bit x 0 = true → bit y (d-1) = true → False

private def window (P : Nat → Bool) (i b : Nat) : State :=
  (List.range b).map fun j => if P (i+j) then 1 else 0

private theorem bit_window {j b : Nat} (h : j < b) :
    bit (window P i b) j = P (i+j) := by
  simp [bit,window,h]

private theorem packing_edge (S : Packing D) (hb : 0 < b)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ b) (i : Nat) :
    memoryEdge D b (window S.bits i b) (window S.bits (i+1) b) := by
  refine ⟨by simp [window],?_,?_⟩
  · intro j hj
    rw [bit_window hj,bit_window (by omega)]
    congr 1; omega
  · intro d hd
    obtain ⟨hp,hl⟩ := hD d hd
    rw [bit_window hb,bit_window (by omega),Nat.add_zero,show i+1+(d-1)=i+d by omega]
    exact S.avoids i d hd

private def route (F : Nat → α) (i n : Nat) : List α :=
  (List.range' i n).map F

private theorem route_walk (F : Nat → α) (h : ∀ i, E (F i) (F (i+1))) (i n : Nat) :
    Walk E (F i) (route F i n) (F (i+n)) := by
  induction n generalizing i with
  | zero => simpa [route] using (Walk.nil (E:=E) (F i))
  | succ n ih =>
    rw [show i+(n+1)=(i+1)+n by omega]
    simpa [route,List.range'_succ] using
      Walk.cons (h i) (ih (i+1))

private theorem Walk.subset_states {D b x l z} (w : Walk (memoryEdge D b) x l z) :
    l ⊆ words 2 b := by
  induction w with
  | nil => simp
  | cons e _ ih => exact List.cons_subset.mpr ⟨mem_words.mpr e.1,ih⟩

private theorem Walk.first [Inhabited α] {E : α → α → Prop} {x l z} (w : Walk E x l z) :
    (l++[z])[0]! = x := by cases w <;> simp

private theorem Walk.successive [Inhabited α] {E : α → α → Prop} {x l z} (w : Walk E x l z)
    {j : Nat} (hj : j < l.length) : E l[j]! (l++[z])[j+1]! := by
  induction w generalizing j with
  | nil => simp at hj
  | cons e tail ih =>
    cases j with
    | zero => simp only [List.cons_append,List.getElem!_cons_zero,List.getElem!_cons_succ]; rwa [tail.first]
    | succ j => simpa using ih (j:=j) (by simpa using hj)

private def cycleAt (l : List State) (i : Nat) : State := l[i%l.length]!

private theorem cycle_edges (h : Walk E x l x) (p : 0 < l.length) (i : Nat) :
    E (cycleAt l i) (cycleAt l (i+1)) := by
  let j := i%l.length
  have hj : j < l.length := Nat.mod_lt _ p
  have he := h.successive hj
  unfold cycleAt
  change E l[j]! l[(i+1)%l.length]!
  rw [← Nat.mod_add_mod]
  change E l[j]! l[(j+1)%l.length]!
  by_cases last : j+1 < l.length
  · rw [Nat.mod_eq_of_lt last]
    simpa [getElem!_pos,List.getElem_append_left,last,hj] using he
  · have eq : j+1 = l.length := by omega
    rw [eq,Nat.mod_self]
    have hx := h.first
    simp [getElem!_pos,List.getElem_append_left,p] at hx
    simpa [eq,getElem!_pos,List.getElem_append_right,p,hx] using he

private theorem coherent (F : Nat → State) (h : ∀ i, memoryEdge D b (F i) (F (i+1))) (i j : Nat)
    (hj : j < b) : bit (F i) j = bit (F (i+j)) 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [(h i).2.1 j hj,ih (i+1) (by omega),show i+1+j=i+(j+1) by omega]

private def loopPacking (h : Walk (memoryEdge D b) x l x) (hp : 0 < l.length)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ b) : Packing D where
  bits i := bit (cycleAt l i) 0
  period := l.length
  positive := hp
  repeats i := by simp [cycleAt]
  avoids i d hd := by
    obtain ⟨pos,bound⟩ := hD d hd
    have e := cycle_edges h hp
    apply fun first second => (e i).2.2 d hd first ?_
    rw [coherent _ e (i+1) (d-1) (by omega),show i+1+(d-1)=i+d by omega]
    exact second

private theorem weight_loop (h : Walk (memoryEdge D b) x l x) (hp : 0 < l.length)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ b) :
    weight (loopPacking h hp hD).bits l.length = l.countP (fun x => bit x 0) := by
  rw [weight, ← List.countP_eq_length_filter]
  have eq : ((List.range l.length).map (cycleAt l)) = l := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [cycleAt,Nat.mod_eq_of_lt h₂,getElem!_pos,h₂]
  conv => rhs; rw [← eq]
  rw [List.countP_map]
  rfl

theorem periodic_mod (h : Periodic P v) (hv : 0 < v) (i : Nat) : P (i%v) = P i := by
  by_cases hi : i < v
  · rw [Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_sub_mod (by omega),periodic_mod h hv (i-v),← h (i-v)]
    congr 1; omega
termination_by i

private def pattern (w : State) (i : Nat) := bit w (i%w.length)

private def valid (D : List Nat) (w : State) := !w.isEmpty &&
  (List.range w.length).all fun i => D.all fun d => !(pattern w i && pattern w (i+d))

private theorem pattern_valid {D w} (h : valid D w = true) : Avoids D (pattern w) := by
  have ⟨_,test⟩ := Bool.and_eq_true_iff.mp h
  intro i d hd h₁ h₂
  have both := List.all_eq_true.mp (List.all_eq_true.mp test (i%w.length)
    (List.mem_range.mpr (Nat.mod_lt _ (by
      cases w with
      | nil => simp [valid] at h
      | cons => simp)))) d hd
  unfold pattern at h₁ h₂
  simp [pattern,Nat.mod_add_mod,h₁,h₂] at both

private def fromPattern (D : List Nat) (w : State) (h : valid D w = true) : Packing D where
  bits := pattern w
  period := w.length
  positive := by cases w <;> simp_all [valid]
  repeats i := by simp [pattern]
  avoids := pattern_valid h

private theorem pattern_window (S : Packing D) (i : Nat) :
    pattern (window S.bits 0 S.period) i = S.bits i := by
  unfold pattern
  have len : (window S.bits 0 S.period).length = S.period := by simp [window]
  rw [len,bit_window (Nat.mod_lt _ S.positive),Nat.zero_add,periodic_mod S.repeats S.positive]

private theorem valid_window (S : Packing D) : valid D (window S.bits 0 S.period) = true := by
  have hn : (window S.bits 0 S.period).isEmpty = false := by
    simp [window,Nat.ne_of_gt S.positive]
  simp only [valid,hn,Bool.not_false,Bool.true_and,List.all_eq_true,pattern_window]
  intro i _ d hd
  cases h₁ : S.bits i <;> cases h₂ : S.bits (i+d) <;> simp_all [S.avoids i d hd]

private def mass (w : State) := weight (pattern w) w.length
private def prefer (s t : State) :=
  if mass s * t.length ≤ mass t * s.length then t else s

private def best (D : List Nat) : List State → State
  | [] => [0]
  | x::xs => let y := best D xs; if valid D x then prefer x y else y

private theorem best_valid (D : List Nat) (ws : List State) : valid D (best D ws) = true := by
  induction ws with
  | nil => simp [best,valid,pattern,bit]
  | cons x xs ih =>
    simp only [best]
    split
    · unfold prefer; split <;> assumption
    · exact ih

private theorem ratio_trans {a b c x y z : Nat} (hy : 0 < y)
    (h₁ : a*y ≤ b*x) (h₂ : b*z ≤ c*y) : a*z ≤ c*x := by
  apply Nat.le_of_mul_le_mul_right _ hy
  calc a*z*y = a*y*z := by ac_rfl
       _ ≤ b*x*z := Nat.mul_le_mul_right _ h₁
       _ = b*z*x := by ac_rfl
       _ ≤ c*y*x := Nat.mul_le_mul_right _ h₂
       _ = c*x*y := by ac_rfl

private theorem best_bound (ws : List State) (w : State) (hw : w ∈ ws) (hv : valid D w = true) :
    mass w * (best D ws).length ≤ mass (best D ws) * w.length := by
  induction ws with
  | nil => simp at hw
  | cons x xs ih =>
    let y := best D xs
    have hy := (fromPattern D y (best_valid D xs)).positive
    change 0 < y.length at hy
    change mass w * (if valid D x then prefer x y else y).length ≤
      mass (if valid D x then prefer x y else y) * w.length
    rcases List.mem_cons.mp hw with rfl | hw
    · simp only [hv,ite_true,prefer]
      split <;> simp_all
    · have bound := ih hw
      split
      · unfold prefer; split
        · exact bound
        · apply ratio_trans (y:=y.length) (b:=mass y) hy bound
          omega
      · exact bound

/-- Finite search over binary periods of at most 2^b positions. -/
def maximizingWord (D : List Nat) (b : Nat) : Word 2 :=
  best D ((List.range (2^b+1)).flatMap (words 2))

def maximizingPacking (D : List Nat) (b : Nat) : Packing D :=
  fromPattern D (maximizingWord D b) (best_valid D _)

theorem maximizingPacking_period_le (D : List Nat) (b : Nat) :
    (maximizingPacking D b).period ≤ 2^b := by
  have bounded (ws : List State) (h : ∀ w ∈ ws, w.length ≤ 2^b) :
      (best D ws).length ≤ 2^b := by
    induction ws with
    | nil => have hp := Nat.pow_pos (n:=b) (by decide : 0 < 2); simp [best]; omega
    | cons w ws ih =>
      have hw := h w (.head _)
      have rest := ih fun x hx => h x (.tail _ hx)
      simp only [best]
      split
      · unfold prefer; split <;> assumption
      · exact rest
  apply bounded
  intro w hw
  obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp hw
  have := List.mem_range.mp hv
  rw [mem_words.mp mem]
  omega

private theorem short_bound (S : Packing D) (hl : S.period ≤ 2^b) :
    weight S.bits S.period * (maximizingPacking D b).period ≤
    weight (maximizingPacking D b).bits (maximizingPacking D b).period * S.period := by
  let w := window S.bits 0 S.period
  have len : w.length = S.period := by simp [w,window]
  have hw : w ∈ (List.range (2^b+1)).flatMap (words 2) :=
    List.mem_flatMap.mpr ⟨S.period,List.mem_range.mpr (by omega),mem_words.mpr len⟩
  have eq : mass w = weight S.bits S.period := by
    simp [mass,len,w,funext (pattern_window S)]
  have bound := best_bound _ _ hw (valid_window S)
  rw [eq,len] at bound
  exact bound

private theorem packing_walk (S : Packing D) (hb : 0 < b)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ b) :
    ∃ x l, Walk (memoryEdge D b) x l x ∧ l.length = S.period ∧
      l.countP (fun s => bit s 0) = weight S.bits S.period := by
  let F i := window S.bits i b
  have closed : F (0+S.period) = F 0 := by
    simp [F,window,Nat.add_comm S.period]
    intro i _; rw [S.repeats]
  let l := route F 0 S.period
  have walk : Walk (memoryEdge D b) (F 0) l (F 0) := closed ▸ route_walk F (packing_edge S hb hD) 0 S.period
  have count : l.countP (fun x => bit x 0) = weight S.bits S.period := by
    unfold l route F weight
    rw [List.countP_map,List.range_eq_range',← List.countP_eq_length_filter]
    apply List.countP_congr
    simp [bit_window hb]
  exact ⟨_,_,walk,by simp [l,route],count⟩

theorem maximizingPacking_optimal (hb : 0 < b) (hD : ∀ d ∈ D, 0 < d ∧ d ≤ b) :
    Optimal (maximizingPacking D b) := by
  intro S
  obtain ⟨x,l,walk,len,count⟩ := packing_walk S hb hD
  have bound := bound_closed (fun x => bit x 0) (E:=memoryEdge D b)
    (u:=weight (maximizingPacking D b).bits (maximizingPacking D b).period)
    (v:=(maximizingPacking D b).period) (by
      intro x xs path simple
      by_cases hp : 0 < xs.length
      · have le := simple.length_le_of_subset path.subset_states
        rw [words_length] at le
        have hl := short_bound (loopPacking path hp hD) (b:=b) le
        change weight (loopPacking path hp hD).bits xs.length * _ ≤ _ * xs.length at hl
        rwa [weight_loop] at hl
      · have : xs = [] := List.length_eq_zero_iff.mp (by omega)
        simp [this]) x l walk
  rwa [count,len] at bound

private theorem simple_at_equality {E : α → α → Prop} (f : α → Bool) (u v : Nat)
    (upper : ∀ x l, Walk E x l x → l.countP f * v ≤ u * l.length)
    (x : α) (l : List α) (path : Walk E x l x) (pos : 0 < l.length)
    (eq : l.countP f * v = u * l.length) :
    ∃ y t, Walk E y t y ∧ t.Nodup ∧ 0 < t.length ∧ t.countP f * v = u * t.length := by
  by_cases simple : l.Nodup
  · exact ⟨_,_,path,simple,pos,eq⟩
  obtain ⟨p,a,m,s,he⟩ := split_duplicate simple
  subst l
  obtain ⟨pre,rest⟩ := path.cut (xs:=p)
  obtain ⟨loop,tail⟩ := rest.cut (xs:=a::m)
  have small := upper _ _ loop
  have other := upper _ _ (pre.append tail)
  apply simple_at_equality f u v upper a (a::m) loop (by simp)
  simp only [List.countP_append,List.countP_cons,List.length_append,List.length_cons,
    Nat.add_mul,Nat.mul_add,Nat.mul_succ] at *
  omega
termination_by l.length
decreasing_by simp_all <;> omega

/-- Each visit to a state scores one when its first bit is set. -/
def cycleWeight (states : List (Word 2)) := states.countP (fun s => bit s 0)

/-- The limiting fraction is the maximum mean of a simple cycle in the b-bit graph.
The comparison includes every closed walk, including those with repeated states. -/
theorem maximum_cycle_mean (hb : 0 < b) (hD : ∀ d ∈ D, 0 < d ∧ d ≤ b) :
    let S := maximizingPacking D b
    let u := weight S.bits S.period
    (∃ x l, Walk (memoryEdge D b) x l x ∧ l.Nodup ∧ 0 < l.length ∧
      cycleWeight l * S.period = u*l.length) ∧
    ∀ x l, Walk (memoryEdge D b) x l x → cycleWeight l * S.period ≤ u*l.length := by
  let S := maximizingPacking D b
  let f (s : State) := bit s 0
  have opt := maximizingPacking_optimal hb hD
  have upper (x l) (path : Walk (memoryEdge D b) x l x) :
      l.countP f * S.period ≤ weight S.bits S.period * l.length := by
    by_cases hp : 0 < l.length
    · have h := opt (loopPacking path hp hD)
      change weight (loopPacking path hp hD).bits l.length * _ ≤ _ * l.length at h
      rwa [weight_loop] at h
    · have : l = [] := List.length_eq_zero_iff.mp (by omega)
      simp [this]
  obtain ⟨x,l,path,len,count⟩ := packing_walk S hb hD
  exact ⟨simple_at_equality f _ _ upper x l path (by rw [len]; exact S.positive)
    (by change l.countP (fun s => bit s 0) * _ = _; rw [count,len]),upper⟩

end RestrictedOverlap
