module
public import P.M56023
public import P.M42600
public import P.M91226
public import P.M41008
public import P.M31150
public import P.M55217
public import P.M21049
public import P.M21962
public import P.M43688

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w835324 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : w178017 L) (cp : v916385 w.toExt) (p₀ : v921748 L)
    (S : w379801 w.tov166225 cp p₀) (sc : w816080) (g : w566519) (w501155 : ℕ → (L ≃ₐ[ℚ] L)) (G : w865716 (w.v072991 1) w.w809109) (m : ℕ)
    (C : w944255 g m G.n w501155 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (w229224 : ℕ) (B : ℝ) (ℛ : v476373 w sc w229224 B),
    1 ≤ m → m ≤ sc.n → w810210 c₀ w S → w947575 w G c (w816080.depth sc m) g p₀ w501155 →
    (∀ r ≤ G.n, w733139 w sc w229224 B m (C.w740982 r)) →
    (∀ k < G.n, w668408 w sc m (G.w990750 k) ∧ w668408 w sc m (G.M k)) →
      dist (S.v885041 (g.β.toNNReal • w854494 ℛ G C.w740982)) (S.v885041 (g.β.toNNReal • w716325 ℛ G C.w740982)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := w552089.w644031 (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g w501155 G m C w229224 B ℛ hm1 hmn hR hF hT hA => ?_⟩
  exact (w552089.w878204 c w cp p₀ S sc g w501155 G m C w229224 B ℛ hm1 hmn hF hT hA).1
    fun k hk => (hc w cp p₀ S sc g w501155 G m C w229224 B ℛ hm1 hmn hR hF hT hA k hk).1

theorem w159415 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : w178017 L) (cp : v916385 w.toExt) (p₀ : v921748 L)
    (S : w379801 w.tov166225 cp p₀) (sc : w816080) (g : w566519) (w501155 : ℕ → (L ≃ₐ[ℚ] L)) (G : w865716 (w.v072991 1) w.w809109) (m : ℕ)
    (C : w944255 g m G.n w501155 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (w229224 : ℕ) (B : ℝ) (ℛ : v476373 w sc w229224 B),
    1 ≤ m → m ≤ sc.n → w810210 c₀ w S → w947575 w G c (w816080.depth sc m) g p₀ w501155 →
    (∀ r ≤ G.n, w733139 w sc w229224 B m (C.w740982 r)) →
    (∀ k < G.n, w668408 w sc m (G.w990750 k) ∧ w668408 w sc m (G.M k)) →
    ∀ w829812 : w131897 → w778835 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (w829812 = G.R ∨ ∃ j < G.N, w829812 = G.w007812 j) →
    ∀ γ : w328301, (∀ k < G.n, w205776 γ (G.X k) = w.w425505 1 (G.X k) fun o => G.v911147 k * w.w623945 1 w829812 o) →
      dist (S.v885041 (g.β.toNNReal • (γ • w716325 ℛ G C.w740982))) (S.v885041 (g.β.toNNReal • w716325 ℛ G C.w740982)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := w552089.w644031 (L := L) c₀
  refine ⟨c, fun w cp p₀ S sc g w501155 G m C w229224 B ℛ hm1 hmn hR hF hT hA w829812 w666257 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with w143865 | hnpos
  · have h0 : w716325 ℛ G C.w740982 = 0 := by simp [w716325, w143865, w381257]
    rw [h0, w834850]
    simp [w143865]
  have w910061 : ∀ {s : Finset ℕ} {u u' : ℕ → w.W.M.F}, (∀ j ∈ s, u j = u' j) → w381257 s u = w381257 s u' := by
    intro s u u' h
    unfold w381257
    rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]
  obtain ⟨γ₀, w123314, w219494⟩ := w552089.w970430 w G w829812 w666257
  let ν : w.W.M.F → S.X := fun y => S.v885041 (g.β.toNNReal • y)
  have w704548 : ∀ (h : w328301) (y : w.W.M.F), ν (h • y) = h • ν y := by
    intro h y
    show S.v885041 (g.β.toNNReal • h • y) = h • S.v885041 (g.β.toNNReal • y)
    rw [w058570.v050755, ← w058570.w527087]
    exact w920300.w379801.w275783 S h (g.β.toNNReal • y)
  let x₀ := w716325 ℛ G C.w740982
  let S₀ := w552089.w420236 ℛ G C.w740982 G.w990750 (G.small (w552089.w625435 w 0 w829812)) 0
  let S₁ := w552089.w420236 ℛ G C.w740982 G.w990750 (G.small (w552089.w625435 w 1 w829812)) 0
  let P₁ := w381257 (Finset.range G.n) fun j => ℛ.w293067 (C.w740982 (G.n - j)) (G.w990750 j) (w205776 γ₀ (w205776 γ (G.X j)))
  have w008460 : G.small (w552089.w625435 w 0 w829812) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [w552089.w625435]
  have w577631 : ∀ j < G.n, w733139 w sc w229224 B m (C.w740982 (G.n - j)) := fun j _ => hT _ (Nat.sub_le _ _)
  have w209012 : γ₀ • x₀ = S₀ := by
    show γ₀ • w381257 _ _ = w552089.w420236 ℛ G C.w740982 G.w990750 (G.small (w552089.w625435 w 0 w829812)) 0
    rw [w093033, w552089.w384761]
    refine w910061 fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [ℛ.eqv (w577631 j hj') (hA j hj').1 γ₀ (G.X j) (G.w522353 hj'), w123314 j hj', w008460]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • w381257 _ _ = _
    rw [w093033, w093033]
    refine w910061 fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hu := G.w522353 hj'
    rw [ℛ.eqv (w577631 j hj') (hA j hj').1 γ (G.X j) hu, ℛ.eqv (w577631 j hj') (hA j hj').1 γ₀ _ (hu.w205776 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← w209012, w704548 γ₀ (γ • x₀), w704548 γ₀ x₀]
    exact ((S.w167406.w733720 γ₀).dist_eq _ _).symm
  have w740289 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (w552089.w420236 ℛ G C.w740982 G.w990750 (G.small (w552089.w625435 w c' w829812)) 0)) (ν x₀) ≤
        G.n * g.β / sc.T := by
    intro c' hc'
    exact (w552089.w878204 c w cp p₀ S sc g w501155 G m C w229224 B ℛ hm1 hmn hF hT hA).2 w829812 w666257 c' hc'
      fun k hk => (hc w cp p₀ S sc g w501155 G m C w229224 B ℛ hm1 hmn hR hF hT hA k hk).2 w829812 w666257 c' hc'
  have w247376 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) :=
    w552089.w101239 c w cp p₀ S sc g w501155 G m C w229224 B ℛ hm1 hmn hF hT hA hnpos w829812 w666257 γ γ₀ hγ w219494
  have h1 := w740289 1 (Or.inr rfl)
  have h0 := w740289 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.w126749.le
  have w144491 : 0 ≤ g.β := g.w751549.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        exact add_le_add (add_le_add w247376 h1) h0
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he w144491]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end w920300.v705012
