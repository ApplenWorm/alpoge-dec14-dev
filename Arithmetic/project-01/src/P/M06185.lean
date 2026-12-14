import P.M03077
import P.M48759

namespace v790910.v297605

open NumberField w217432
variable {K : w870640}
variable [NumberField K] {w : w793557 K}

theorem w198529 (E : v200799 w) {N q : ℕ} (hw : ¬ w385141 w N) {g : RingAut w340002} (hg : w963085 E.e q g)
    {z : w340002} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.w093269, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (w711555.w538164 hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (w711555.w853830 hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {ρ : Representation R (v419327 K) M}
end v790910.v297605
