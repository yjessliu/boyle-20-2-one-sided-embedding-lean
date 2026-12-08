import BoyleEmb.NotEmbeds
import BoyleEmb.Entropy
import BoyleEmb.Periodic

/-!
# Main theorem: negative answer to Boyle's Question 20.2 (with (H3) added), `N = 2`
-/

namespace BoyleEmb

theorem boyleQ20_2Answer : BoyleQ20_2Answer :=
  ⟨e0IsSubshift, e0Mixing, e0H1, e0H2, e0H3, e0NotEmbeds⟩

end BoyleEmb
