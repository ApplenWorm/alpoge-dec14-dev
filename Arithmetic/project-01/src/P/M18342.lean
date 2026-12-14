import P.M32347

namespace w595962

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix w357067 w357067.w664428

def w798036 {p g : ℕ} [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) (y : w529675 (Fin g) 8 → w340002) : Prop :=
  ∀ a b : w529675 (Fin g) 8, ∃ b' t, w561525.up b' = w561525.up b + 2 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

theorem w650494 {p g : ℕ} [Fact p.Prime] {ι : w340002 →+* PadicAlgCl p} {y : w529675 (Fin g) 8 → w340002} : w798036 ι y ↔
    ∀ b : w529675 (Fin g) 8, ∃ b', (∃ l, 4 • (v749107 b' - v749107 b) = w502884 l) ∧ y b' ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have w305471 (b b' : w529675 (Fin g) 8) (t) : w561525.up b' = w561525.up b + 2 • t ↔ 4 • (v749107 b' - v749107 b) = w502884 t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (w305471 b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (w305471 b c t).2 q, z, le a⟩

theorem w683817.w032898 {K : w870640} [NumberField K] {A : w807688.w589644 K} {e : w340002 →+* ℂ} {g k : ℕ}
    (F : w683817 A e g) {Ω} {y : w529675 (Fin g) 8 → w340002} (k₀ : k ≠ 0) (cover : w041200 F.exp.ker Ω k)
    (rep : v760179 e y (w071700 8 Ω)) {w : w807688.w793557 K} (odd : ¬ w807688.w385141 w 2) :
    w807688.w966096 A w ↔ ∀ E : w807688.v200799 w, w798036 E.e y ∧ ∀ s : w807688.v419327 K, w807688.w963085 E.e 1 s.1 →
      ∀ P : w807688.w207321 A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, w568087, hy⟩ := rep
  simp only [w650494]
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
  have w269440 (E : w807688.v200799 w) (m : ℕ) : w807688.w385141 w m ↔ E.p ∣ m :=
    (v200799.w093269 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : w807688.v200799 w) := w597144 (ι := E.e) b (fun q => odd ((w269440 E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c => ((h E).1 c).imp fun c' q =>
    ⟨(w305471 c c').2 q.1, w906315 _ w568087 value q.2⟩⟩ γ f m R fun d => o ((w269440 E m).2 d)⟩
  obtain ⟨four, w599872⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((w269440 E m).1 d)
  exact ⟨fun c => (w599872 c).imp fun c' q =>
    ⟨(w305471 c c').1 q.1, w906315 E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end w595962
