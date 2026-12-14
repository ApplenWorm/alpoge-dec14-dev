import P.M91000
import P.M86607
import P.M37438
import P.M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w256058
open Matrix w559729 MvPowerSeries
theorem w304981 (hP : w807187) (hO : w078335) (hH : w805504) : w522381 := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨w915672, -, h3⟩ := hH s
  obtain ⟨w905775, c0, h4⟩ := w056184 s.hH.1
  refine ⟨c1 + c2 + w915672 + w905775 + s.s.N * (s.s.N * (3 * c₀)), by omega, ?_⟩
  rintro p e rfl hc r Λ N b h h' G G' Γ ⟨G₀, G₀', γ, -, -, -, pr, ar, u, u'⟩
  have hp := e.v.hp.1
  have w := w858843 e.tow681938
  have W := r.w857491.1.1
  obtain ⟨O, w384715, w382937, sat⟩ := r.w318654
  replace h1 := h1 Λ p e.μ hp (by omega) w
  have a := ((h1 _ _ N G₀ G₀' γ W pr).2.2 1 r.φ₁ G G' Γ r.w857491.1 ar).1
  have a' : Pair p e.H e.μ Λ r.φ N (G.map r.ι) (G'.map r.ι) (Γ.map r.ι) := ⟨⟨w215020 a.wn.1 _, w215020 a.wn.2 _⟩, w049925 a.up _, w796729 a.w067924 _ r.w857491.2.1⟩
  have un : ∀ G : w427199 _ (w413510 1 e.W), ¬ (p : w413510 1 e.W) ∣ w644965 e.H e.μ G → IsUnit (w644965 e.H e.μ (G.map r.ι)) := fun G u =>
    w153437 w382937 ((Ideal.span_singleton_le_iff_mem _).2 (v511422 O)) fun t => u (sat _ ((Ideal.mem_span_singleton.1 t).trans (r.ι.map_det _).symm.dvd))
  obtain ⟨Z, z, F⟩ := h2 Λ p e.μ hp (by omega) w r.O r.φ N _ _ _ O w384715
    (fun a h => Ideal.mem_span_singleton.1 (w382937.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) a' (un G u) (un G' u')
  have up := (h1 _ _ N _ _ _ O a').1.up
  rw [w883372 r.w857491.2.1] at F up
  obtain ⟨⟨k, w087246⟩, w105579⟩ := v798554 r.ι (((h4 p e.μ hp (by omega) w).2 _ _ W.2 (Ideal.mem_span_singleton_self _)).map C) O.1
    (fun i e => z i (right_ne_zero_of_mul e)) F up
  obtain ⟨a, s, e1, e2, w694113⟩ := val r.ι sat O.1 (fun t => w382937.ne_top (Ideal.span_singleton_eq_top.2 t)) w087246
  obtain ⟨j, hj⟩ := not_forall.1 fun t => e2 ((map_natCast C p).symm.dvd.trans (w315291.2 t))
  refine ⟨j, ⟨Z, z, F, fun i => (h3 p e rfl (by omega) r).2 s j (Z i) hj (w694113 _ (w105579 i)) j le_rfl⟩, fun d1 d2 => ?_⟩
  have := w990299 (v139598 e.H e.μ e.W) (w383220 e.H e.μ (C : e.W →+* w413510 1 e.W)) (w076255 (w827519 (w066322 r.w857491.1.2.2.1 r.w857491.1.2.2.2) hp.two_le (w072818 r.φ₁ G) rfl (fun _ => rfl)
    (fun i j => w690429.2 (d1 i j)) (fun i j => w690429.2 (d2 i j)) N))
  refine (w350803 W.1 (Eq.mp (congrArg (v593690 _) e1) this) hj).trans ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc e.s.N]
  exact Nat.mul_le_mul_right _ le_add_self
end w581521.w380013.w256058
