import OMAStatements.S_mo_159418
import Mathlib

-- Source: https://mathoverflow.net/questions/159418
-- Explicit toric witnesses from the supplied construction.

open OMA.S_mo_159418

private def heightsX : Heights :=
  ![10, 10, 10, 10, 10, 10, 16, 19, 24]

private def heightsY : Heights :=
  ![10, 10, 10, 10, 10, 10, 16, 13, 24]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem smoothX : isSmoothModel heightsX = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem smoothY : isSmoothModel heightsY = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem vertexX : isVertex heightsX (8, 2, 0) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem vertexY : isVertex heightsY (7, 0, 8) = true := by
  decide +kernel

-- Both blow-ups determine the primitive valuation ray (2, 1, 1).
private theorem commonRay :
    blowUpRay (8, 2, 0) 1 = blowUpRay (7, 0, 8) 2 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_159418.main := by
  refine ⟨heightsX, heightsY, (8, 2, 0), (7, 0, 8), 1, 2,
    smoothX, smoothY, vertexX, vertexY, ?_, ?_, commonRay, ?_⟩
  · decide
  · decide
  · decide
