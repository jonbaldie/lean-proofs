import LeanProofs.Research.FourIntervals.Replay

namespace FourIntervals
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def gapsMatrix : Matrix :=
  [[1, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 1, 0],
   [0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1]]

run_cmd Replay.certify `gapsChecked gapsMatrix (include_str "walls/gaps.tree")

end FourIntervals
