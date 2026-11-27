import LeanProofs.Research.FourIntervals.Replay

namespace FourIntervals
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def widthsMatrix : Matrix :=
  [[1, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 1, 0, 0],
   [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 1]]

run_cmd Replay.certify `widthsChecked widthsMatrix (include_str "walls/widths.tree")

end FourIntervals
