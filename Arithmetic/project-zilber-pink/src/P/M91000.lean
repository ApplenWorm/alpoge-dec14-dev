import P.M86397
import P.M85169

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w256058
open Matrix w559729 MvPowerSeries

theorem w858843 (s : w681938) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
theorem w883372 {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) {n : ℕ}
    (G Γ : w427199 n A) (N : ℕ) : w684781 ψ (G.map τ) (Γ.map τ) N = (w684781 φ G Γ N).map τ := by
  have : w072818 ψ (G.map τ) N = (w072818 φ G N).map τ := by
    induction N with
    | zero => exact (Matrix.map_one _ (map_zero τ) (map_one τ)).symm
    | succ N ih => rw [w072818, w072818, ih, Matrix.map_mul, v817012 e]
  rw [w684781, w684781, this, Matrix.map_mul, v817012 (w740874 e N)]
theorem w383220 {n l : ℕ} (H : w692049.w555103 n l) (μ) {A B : Type} [CommRing A] [CommRing B] (τ : A →+* B) : (v139598 H μ A).map τ = v139598 H μ B :=
  (diagonal_map (map_zero τ)).trans (by simp [v139598, apply_ite τ])
theorem v798554 {n l p N : ℕ} {H : w692049.w555103 n l} {μ Λ} {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) (E : w161820 H μ S) (r : IsRegular (p : O))
    {M : w427199 n S} {Z : w295602 n O} (z : w135607 H μ Λ Z) (F : w925180 H μ (ex H Z * M.map ι)) (u : w938593 p H Λ N (M.map ι)) :
    (∃ k, ι (v879687 H μ M.adjugate).det ∣ p ^ k) ∧ ∀ i, ι (v879687 H μ M.adjugate).det * Z i ∈ ι.range := by
  have E' := E.map ι
  have z' : w135607 H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
  have kf : M.adjugate.map ι * ex H (-Z) * (ex H Z * M.map ι) = ι M.det • 1 := by
    rw [mul_assoc, ← mul_assoc (ex H (-Z)), E'.w881410 z, one_mul, ← Matrix.map_mul, adjugate_mul, w937859, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have k : w925180 H μ (M.adjugate.map ι * ex H (-Z)) := w304167 F (by rw [det_mul]; exact (w433939 (E'.w107602 z)).isRegular.mul (w499337 r u))
    fun i j h => by rw [kf, Matrix.smul_apply, one_apply_ne fun q => h.ne (by rw [q]), smul_zero]
  obtain ⟨a, b⟩ := w627130 ι (h := E.h) (w383220 H μ ι) v747052 (E'.w048372 z') (by rw [E.w487169 ι E']; exact E'.w587601 z') (w303802 z)
    (by rw [E.w487169 ι E']; exact E'.w749617) (E'.w591590.1 k).1 kf
  obtain ⟨M', e⟩ := u.2.1
  rw [ι.map_det M] at a
  exact ⟨⟨_, a.trans (w004309 e)⟩, b⟩

theorem w973278 (hP : w875007) (hO : w869935) (hH : w271132) : w759304 := fun c₀ s => by
  obtain ⟨c1, -, h1⟩ := hP _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hO _ _ s.H s.hH.1
  obtain ⟨w915672, -, h3⟩ := hH s
  obtain ⟨w905775, c0, h4⟩ := v392561 s.hH.1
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
