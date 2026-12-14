import P.M32588
import P.M75688
import P.M96398

namespace w595962

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix w357067 w357067.w664428

theorem w906315 {I : Type} {p : ℕ} [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) {e : w340002 →+* ℂ} {c c' : ℂ}
    {y y' : I → w340002} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem w392465 {n g : ℕ} {y : w529675 (Fin g) 8 → w340002} : w667936 n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : w340002 →+* PadicAlgCl p), n < p → ∀ b : w529675 (Fin g) 8, ∃ b', (∃ l, 4 • (v749107 b' - v749107 b) = w502884 l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have w305471 (b b' : w529675 (Fin g) 8) (t) : w561525.up b' = w561525.up b + 2 • t ↔ 4 • (v749107 b' - v749107 b) = w502884 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (w305471 b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (w305471 b c t).2 q⟩, rfl⟩, z, le a⟩

theorem w719430 : w299474 := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, w568087, hy⟩
  rw [w392465]
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨P, hP⟩ := s.w867373
  let j : V (Fin g) →+ w632472 (w321856 A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ w443008 Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ := w954979 (A := w321856 A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact w118873.2 ⟨_, P.injective (by rw [hP]; exact q.symm.trans (w996971 _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := w118873.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (w996971 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, N₀, hj⟩ hε
  have point (c : w529675 (Fin g) 8) : v382633 (w837989 c) = v749107 c := by ext <;> simp [v749107, v382633, w837989]
  have value (c) : κ * e (y c) = X.c * e (X.θ (w837989 c)) := (congrFun hy c).symm.trans (point c ▸ X.w457948.w456816 (w837989 c) :)
  have c₀ : X.c ≠ 0 := (w335630 X.w457948 0).elim fun _ => left_ne_zero_of_mul
  have w305471 (c c' : w529675 (Fin g) 8) : 4 • (w837989 c' - w837989 c) ∈ w123946.w829584 _ ↔ ∃ l, 4 • (v749107 c' - v749107 c) = w502884 l := by
    rw [w663529.w495393, show v382633 (4 • (w837989 c' - w837989 c)) = 4 • (v749107 c' - v749107 c) by ext <;> simp [v749107, v382633, w837989]]
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) (lt : n < p) :=
      (w597144 (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : v200799 (w711555.v113605 (ι.comp (algebraMap K w340002))) := ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d => o (Int.natCast_dvd_natCast.1 ((E.w093269 _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q => ⟨(w305471 c c').1 q.1, w906315 ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : v200799 w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p := (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.w093269 _).1 ((v200799.w093269 ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (w597144 (ι := E'.e) b (by omega) (by decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q => ⟨(w305471 c c').2 q.1, w906315 _ w568087 value q.2⟩⟩ γ f m R
      fun d => o ((D.w093269 _).2 (Int.natCast_dvd_natCast.2 d))

end w595962
