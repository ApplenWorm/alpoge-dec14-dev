import P.M42461
import P.M62003
import P.M96394
set_option autoImplicit false

noncomputable section
namespace w228282.G
open Matrix Complex w810138
open w810138.w994896 (w864701 L w744042 w902096 w447294 w101995 w792351 w306342 w654583 w684624 v054026 w871141 w646542 w091238 w545402 w862089 w335355 w353593 w943200 w488775 w603971 w184759 w911025)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : w300491 (g + r)} {u : ℕ → v460876 (g + r) ℤ}

def w851932 {G : ℕ} (P : ℕ → v460876 G ℂ) (U U' : Set (v460876 G ℚ)) : Prop := ∀ A ∈ U, ∃ A' : ℕ → v460876 G ℚ, (∀ K, A' K ∈ U') ∧
  (w488775 fun K => v083616 (A' K)) ∧ w943200 fun K => P K * v083616 A - v083616 (A' K) * P K
theorem w501138 {G : ℕ} : v083616 (1 : v460876 G ℚ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem w150641 {G : ℕ} {u w : ℕ → v460876 G ℤ} (w555095 : ∀ N N', 0 < N' → N ∣ N' → w217070 N (u N) (u N'))
    (hw : ∀ N, 0 < N → w217070 N (w N * u N) 1) {U U' : Set (v460876 G ℚ)} (h : w851932 (fun K => w871141 (u K)) U U') : v743419 u U U' := by
  intro N hN A hA
  obtain ⟨A', a, b, c⟩ := h _ hA
  have w585824 := w994896.w023002 (X := fun K => u K * w K) fun K hK => by
    rw [map_mul]; exact mul_eq_one_comm.1 (by simpa using w545402.1 (hw K hK))
  obtain ⟨K₁, p1, h1⟩ := (c.mul (w994896.w741317 w)).add (b.w998765 w585824) 1 one_pos
  obtain ⟨K₂, p2, h2⟩ := c N hN
  have p : 0 < K₁ * K₂ * N := by positivity
  obtain ⟨Z, e⟩ := h1 _ p ((Dvd.intro _ rfl).mul_right _)
  obtain ⟨Z', e'⟩ := h2 _ p ((Dvd.intro_left _ rfl).mul_right _)
  have k := w545402.1 (w555095 N _ p (Dvd.intro_left _ rfl))
  generalize K₁ * K₂ * N = K at *
  have q : v083616 (v886128 A) = w871141 A := w393787 A
  simp only [q, map_mul, Nat.cast_one, one_smul] at e e'
  have f : w871141 (u K * A * w K - Z) = v083616 (A' K) := by
    rw [map_sub, map_mul, map_mul, show w871141 Z = _ from e.symm]; noncomm_ring
  refine ⟨u K * A * w K - Z, (w865829 ((w393787 _).trans f) : v886128 _ = _) ▸ a K, w545402.2 ?_⟩
  rw [← f, ← map_mul, ← map_mul] at e'
  rw [map_mul, map_mul, k, ← map_mul, ← map_mul]; exact w545402.1 (w994896.w845623 e')
theorem w599661 {G : ℕ} {u : ℕ → v460876 G ℤ} {U U' : Submodule ℚ (v460876 G ℚ)} (h : v743419 u U U') : w851932 (fun K => w871141 (u K)) U U' := by
  intro A hA
  obtain ⟨D, A₀, hD, e⟩ := w994896.w542386 A
  have : ∀ K, ∃ B, v886128 B ∈ U' ∧ (0 < K → w217070 K (u K * A₀) (B * u K)) := fun K => by
    rcases K.eq_zero_or_pos with rfl | hK
    · exact (h 1 one_pos A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, by simp⟩
    · exact (h K hK A₀ (e ▸ U.smul_mem _ hA)).imp fun _ a => ⟨a.1, fun _ => a.2⟩
  choose B w747348 w583709 using this
  have q : ∀ X : v460876 G ℤ, v083616 ((D : ℚ)⁻¹ • v886128 X) = (D : ℂ)⁻¹ • w871141 X := fun X => by
    rw [w315169, Rat.cast_inv, Rat.cast_natCast]; exact congrArg _ (w393787 X)
  refine ⟨fun K => (D : ℚ)⁻¹ • v886128 (B K), fun K => U'.smul_mem _ (w747348 K), by simp only [q]; exact (w994896.w741317 B).v964276 hD,
    ((w994896.w138995 w583709).v964276 hD).congr fun K _ => ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℚ) ≠ 0 by exact_mod_cast hD.ne') A, ← e, q, q, w994896.w110250, w994896.w110250, smul_sub,
    mul_smul_comm, smul_mul_assoc]; rfl
theorem w253933 {G : ℕ} {P Q : ℕ → v460876 G ℂ} {α α' β β' : v460876 G ℚ} (ha : α' * α = 1) (hb : β' * β = 1)
    (e : w943200 fun K => Q K * v083616 α - v083616 β * P K) {U U' V V' : Set (v460876 G ℚ)} (h : w851932 Q V V') (h1 : ∀ A ∈ U, α * A * α' ∈ V)
    (h2 : ∀ A ∈ V', β' * A * β ∈ U') : w851932 P U U' := fun A hA => by
  obtain ⟨A', a, b, c⟩ := h _ (h1 A hA)
  have ha' : v083616 α' * v083616 α = 1 := by rw [← w728465, ha, w501138]
  have hb' : ∀ z, v083616 β' * (v083616 β * z) = z := fun z => by rw [← mul_assoc, ← w728465, hb, w501138, one_mul]
  refine ⟨_, fun K => h2 _ (a K), by simp only [w728465]; exact ((w377508 β').mul b).mul (w377508 β),
    ((w377508 β').w998765 (((c.mul (w377508 α)).v121055 (e.mul (w377508 A))).add (b.w998765 e))).congr fun K _ => ?_⟩
  simp only [w728465, mul_add, mul_sub, sub_mul, mul_assoc, ha', hb', mul_one]; abel
theorem w292373 {G : ℕ} {u u' : ℕ → v460876 G ℤ} {α β : v460876 G ℚ} (h : w502244 u u' α β) :
    w943200 fun K => w871141 (u' K) * v083616 α - v083616 β * w871141 (u K) := by
  obtain ⟨D, A, B, hD, a, b, c⟩ := h
  refine ((w994896.w138995 c).v964276 hD).congr fun K _ => ?_
  rw [w994896.w110250, w994896.w110250, show w646542 A = (D : ℂ) • v083616 α from (w393787 A).symm.trans ((congrArg v083616 a).trans (w315169 _ _)),
    show w646542 B = (D : ℂ) • v083616 β from (w393787 B).symm.trans ((congrArg v083616 b).trans (w315169 _ _)), mul_smul_comm,
    smul_mul_assoc, ← smul_sub, inv_smul_smul₀ (by exact_mod_cast hD.ne')]; rfl
def w107538 (𝔥 : Lie g) : Submodule ℚ (v460876 g ℚ) := Submodule.span ℚ {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A}
theorem w910817 {𝔥 : Lie g} {a : v460876 g ℚ} (h : a ∈ w107538 𝔥) : a ∈ 𝔥 :=
  (Submodule.span_le (p := 𝔥.toSubmodule)).2 (by rintro _ ⟨A, a, B, b, rfl⟩; exact 𝔥.lie_mem a b) h
theorem w533483 (w285968 : w129794) {τ : w300491 g} (hτ : τ ∈ w499241 g) {𝒯 : Set (v460876 g ℚ)} (h : ∀ X ∈ 𝒯, w040329 τ * toR X = toR X * w040329 τ) :
    ∀ a ∈ w810138.v804134 τ, ∀ X ∈ 𝒯, a * X = X * a := fun a ha =>
  let ⟨𝔷, p, q⟩ := (w285968 g).2.2.2.1 𝒯
  (p a).1 (((w285968 g).2.2.2.2 τ hτ).2 𝔷 ((q _).2 h) ha)
theorem w255174 (w285968 : w129794) (w485162 : w814132) (w002667 : w645496.w914779) (w391106 : w573373) {τ τ' : w300491 g} {u : ℕ → v460876 g ℤ} (m : w180751 σ τ τ' u) :
    w851932 (fun K => w871141 (u K)) (w107538 (w810138.v804134 τ)) (w107538 (w810138.v804134 τ')) := fun A hA => by
  obtain ⟨-, -, ⟨𝔩, H⟩, h, -⟩ := w002667 g τ m.src
  obtain ⟨w431854, t', c, -, -, le, -⟩ := (w391106 g σ τ τ' u m).2 𝔩 H.1
  obtain ⟨A', a, b⟩ := w599661 (U := 𝔩.toSubmodule) (U' := w431854.toSubmodule) c A ((Submodule.span_le (p := 𝔩.toSubmodule)).2 (by
    rintro _ ⟨X, x, Y, y, rfl⟩
    obtain ⟨X', x1, w838305⟩ := h 𝔩 H X x
    obtain ⟨Y', w223984, y2⟩ := h 𝔩 H Y y
    have e1 := w533483 w285968 m.src (𝒯 := {X - X'}) (by simpa using w838305) Y y _ rfl
    have e2 := w533483 w285968 m.src (𝒯 := {Y - Y'}) (by simpa using y2) X' (H.2.1 x1) _ rfl
    rw [show X * Y - Y * X = X' * Y' - Y' * X' by linear_combination (norm := noncomm_ring) e2 - e1]
    exact 𝔩.lie_mem x1 w223984) hA)
  refine ⟨A', fun K => Submodule.span_mono ?_ (((w485162 g w431854 τ').2 t').2.1 _ (a K)), b⟩
  rintro _ ⟨X, x, Y, y, e⟩
  exact ⟨X, le H.2.1 x, Y, le H.2.1 y, e⟩
variable {𝔥 : Lie g} {B : Submodule ℚ (w772616 g r ℚ)} {L₀ 𝔲 : Sub r}
theorem v532134 (m1 : w819929) (t : w279396 𝔥 B L₀) {c a v S} : v602622 c a v S ∈ mk true 𝔥 B L₀ ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L₀ := by
  rw [((m1 g r).2.2.2 true 𝔥 B L₀ t).1]
  refine ⟨fun ⟨c', _, a', x, v', y, S', z, e⟩ => ?_, fun ⟨x, y, z⟩ => ⟨c, by simp, a, x, v, y, S, z, rfl⟩⟩
  obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 e
  exact ⟨x, y, z⟩
theorem w581087 (m1 : w819929) (t : w279396 𝔥 B L₀) {A} :
    A ∈ v537254 (mk true 𝔥 B L₀) ↔ ∃ c, ∃ a ∈ w107538 𝔥, ∃ v ∈ B, ∃ S ∈ L₀, A = v602622 c a v S := by
  have p : ∀ c a (v : w772616 g r ℚ) S, w769232 (v602622 c a v S) = a := fun c a v S => ((m1 g r).1 ℚ c c 0 a a v v S S).2.2.1
  have q : ∀ c c' a a' (v v' : w772616 g r ℚ) S S', a ∈ 𝔥 → a' ∈ 𝔥 →
      w769232 (v602622 c a v S * v602622 c' a' v' S' - v602622 c' a' v' S' * v602622 c a v S) = a * a' - a' * a := fun c c' a a' v v' S S' x y => by
    rw [((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2 (t.1 a x) (t.1 a' y), p]
  have h := ((m1 g r).2.2.2 true 𝔥 B L₀ t).1
  have e : {C | ∃ A ∈ mk true 𝔥 B L₀, ∃ A' ∈ mk true 𝔥 B L₀, C = w769232 (A * A' - A' * A)} =
      {C | ∃ A ∈ 𝔥, ∃ B ∈ 𝔥, C = A * B - B * A} := by
    refine Set.ext fun C => ⟨fun ⟨X, x, Y, y, e⟩ => ?_, fun ⟨a, x, b, y, e⟩ => ⟨v602622 0 a 0 0,
      (v532134 m1 t).2 ⟨x, zero_mem _, zero_mem _⟩, v602622 0 b 0 0, (v532134 m1 t).2 ⟨y, zero_mem _, zero_mem _⟩,
      e.trans (q _ _ _ _ _ _ _ _ x y).symm⟩⟩
    obtain ⟨c, -, a, x', v, -, S, -, rfl⟩ := (h X).1 x
    obtain ⟨c', -, a', y', v', -, S', -, rfl⟩ := (h Y).1 y
    exact ⟨a, x', a', y', e.trans (q _ _ _ _ _ _ _ _ x' y')⟩
  rw [v537254, e]
  refine ⟨fun ⟨x, y⟩ => ?_, ?_⟩
  · obtain ⟨c, -, a, -, v, w573381, S, hS, rfl⟩ := (h A).1 x
    exact ⟨c, a, p c a v S ▸ y, v, w573381, S, hS, rfl⟩
  · rintro ⟨c, a, x, v, y, S, z, rfl⟩
    exact ⟨(v532134 m1 t).2 ⟨w910817 x, y, z⟩, (p c a v S).symm ▸ x⟩
def w681938 (𝔲 : Sub r) (T : w300491 (g + r)) (B : Submodule ℚ (w772616 g r ℚ)) (L₀ : Sub r) : Prop :=
  w279396 (w810138.v804134 (v918804 T)) B L₀ ∧ 𝔲 ≤ L₀ ∧ w340883 T ∈ w821985 ℝ B ∧ w833695 T ∈ w821985 ℂ L₀
theorem w557184 (w285968 : w129794) (m1 : w819929) (w743280 : w008834) (w605206 : w537219) (hT : T ∈ w982834 g r) (s : w681938 𝔲 T B L₀) :
    w240665 𝔲 T ≤ mk true (w810138.v804134 (v918804 T)) B L₀ ∧ 2 * w457948 (mk true (w810138.v804134 (v918804 T)) B L₀) T =
      2 * sd (v918804 T) + Module.finrank ℚ B + 2 * Module.finrank ℚ L₀ := by
  have a := ((w605206 g r T hT).2.1 _ B L₀ s.1).1.2 ⟨((w285968 g).2.2.2.2 _ hT.2).1, s.2.2⟩
  obtain ⟨-, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ B L₀ s.1
  refine ⟨sup_le (((w743280 g r).2.2 T hT).2.1 _ a.2.2) fun A hA => ?_, ?_⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    exact (v532134 m1 s.1).2 ⟨zero_mem _, zero_mem _, s.2.1 hS⟩
  · have := (((w605206 g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _
      ((v532134 m1 s.1).2 ⟨zero_mem _, zero_mem _, zero_mem _⟩))).2.2.2 (((w743280 g r).2.2 T hT).2.2.1 _ a).1).2.2
    rwa [e0, e1, e2] at this
theorem v022429 (w285968 : w129794) (m1 : w819929) (w743280 : w008834) (w605206 : w537219) (hT : T ∈ w982834 g r) (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (w : v599993 g r ∈ v804134 T) : ∃ B L₀, w681938 𝔲 T B L₀ ∧ w240665 𝔲 T = mk true (w810138.v804134 (v918804 T)) B L₀ := by
  have a := (((w743280 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have w' : v599993 g r ∈ w240665 𝔲 T := (le_sup_left : v804134 T ≤ w240665 𝔲 T) w
  obtain ⟨t, -, e, -⟩ := (w605206 g r T hT).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ w')
  obtain ⟨w747348, w583709⟩ := ((w605206 g r T hT).2.1 _ _ _ t).1.1 (e w' ▸ a)
  have le := ((w285968 g).2.2.2.2 _ w747348.1).2 _ w747348.2.2
  have s : w681938 𝔲 T (v527400 (w240665 𝔲 T)) (v638756 (w240665 𝔲 T)) := ⟨⟨fun A h => t.1 A (le h), t.2.1, fun x h => t.2.2.1 x (le h), t.2.2.2⟩,
    fun S h => Submodule.subset_span ((le_sup_right : v482476 g 𝔲 ≤ w240665 𝔲 T) (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩)), w583709⟩
  refine ⟨_, _, s, le_antisymm (w557184 w285968 m1 w743280 w605206 hT s).1 fun A h => (e w').ge ?_⟩
  obtain ⟨c, -, x, hx, v, w573381, S, hS, rfl⟩ := (((m1 g r).2.2.2 true _ _ _ s.1).1 A).1 h
  exact (v532134 m1 t).2 ⟨le hx, w573381, hS⟩
theorem w160631 (w066881 : w867821) (b : w772616 g r ℚ) {c : w599178 r ℚ} (hc : c.IsSymm) : v879467 (v453658 1 b c) :=
  (((w066881 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
theorem w537616 {α : v460876 (g + r) ℚ} (h : v879467 α) : α⁻¹ * α = 1 ∧ α * α⁻¹ = 1 :=
  ⟨nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), mul_nonsing_inv _ (SymplecticGroup.symplectic_det h.1)⟩
theorem w879544 (w066881 : w867821) (b : w772616 g r ℚ) (c : w599178 r ℚ) (t : ℚ) {a : v460876 g ℚ} (ha : w238469 a) (v S) : v453658 1 b c * v602622 t a v S =
    v602622 t a (v - a * b + t • b) (S + w601501 b v - (2 : ℚ)⁻¹ • w601501 b (a * b) + (2 * t) • c) * v453658 1 b c := by
  simpa only [inv_one, one_mul, mul_one, Matrix.one_mul] using (((w066881 g r).1 ℚ).2.2 1 (one_mem _) b c).2.2 t a v S ha
theorem v034729 (w079641 : v972529) (w285968 : w129794) (w599009 : w997614) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219)
    (hT : T ∈ w982834 g r) (hu : ∀ S ∈ 𝔲, S.IsSymm) (s : w681938 𝔲 T B L₀)
    (h : w457948 (mk true (w810138.v804134 (v918804 T)) B L₀) T ≤ w457948 (w240665 𝔲 T) T) : w240665 𝔲 T = mk true (w810138.v804134 (v918804 T)) B L₀ := by
  obtain ⟨b, c, hc, w⟩ := (w605206 g r T hT).1
  obtain ⟨a1, a2, -⟩ := w828416 w079641 w894543 hT (one_mem _) b hc
  rw [((w079641 g).2.2.1 _).1] at a2
  obtain ⟨B₁, L₁, s₁, e⟩ := v022429 w285968 m1 w743280 w605206 a1 hu w
  obtain ⟨-, -, c1, c2⟩ := w399601 g r _ (w160631 w066881 b hc)
  obtain ⟨d1, d2⟩ := w557184 w285968 m1 w743280 w605206 hT s
  have d3 := (w557184 w285968 m1 w743280 w605206 a1 s₁).2
  rw [← e, ((c2 _ _ (c1 𝔲 T hT)).2.2 T hT).2.2.2, a2] at d3
  have f : ∀ v ∈ B₁, ∀ S ∈ L₁, v ∈ B ∧ S - w601501 b v ∈ L₀ := fun v w573381 S hS => ((v532134 m1 s.1 (c := 0) (a := 0)).1
    (d1 ((c1 𝔲 T hT _).2 (by
      rw [w879544 w066881 b c 0 (by simp [w238469]), mul_assoc, (w537616 (w160631 w066881 b hc)).2, mul_one, e]
      exact (v532134 m1 s₁.1).2 ⟨zero_mem _, by simpa using w573381, by simpa [w601501] using hS⟩)))).2
  have f1 : B₁ ≤ B := fun v w573381 => (f v w573381 0 (zero_mem _)).1
  have f2 : L₁ ≤ L₀ := fun S hS => by simpa [w601501] using (f 0 (zero_mem _) S hS).2
  have r1 := Submodule.finrank_mono f1
  have r2 := Submodule.finrank_mono f2
  rw [Submodule.eq_of_le_of_finrank_le f1 (by omega), Submodule.eq_of_le_of_finrank_le f2 (by omega), a2] at e
  have := ((w599009 _ _ (w160631 w066881 b hc).1).2.2 _ _ (c1 𝔲 T hT)).1
  rw [e] at this
  exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le d1 this.le)

end w228282.G
