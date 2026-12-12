import Target
import KrausOperators
import FixedProjections

theorem wishpool_solution : wishpool_target_prop := by
  intro n T ι v hCP hone hunit hfixed hspan hgraph
  obtain ⟨K, hK⟩ := KrausOperators.exists_kraus T hCP
  exact FixedProjections.map_identity T K hK hone ι v hunit hfixed hspan hgraph
