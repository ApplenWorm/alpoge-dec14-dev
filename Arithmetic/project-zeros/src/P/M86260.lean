module

public import P.M91504
public import P.M99929
public import P.M09036
public import P.M69988
public import P.M12757
public import P.M06293

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field
open w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032 w883580.Field.v690086.w993584.w323032.w426546 w920300.w665938

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

abbrev w176697 {ι : Type} (x y : ι) : Type := {z : ι // z ≠ x ∧ z ≠ y}

def w508981 {ι : Type} (q : ι → ℕ) (x y : ι) : w176697 x y ⊕ Unit → ℕ := Sum.elim (fun z => q z.1) (fun _ => q y)

instance w426583 {ι : Type} (q : ι → ℕ) [∀ z, NeZero (q z)] (x y : ι) (γ : w176697 x y ⊕ Unit) :
    NeZero (w508981 q x y γ) := by
  cases γ <;> simp only [w508981, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def v776592 {ι : Type} [DecidableEq ι] (a : ι → w354910 L) (x y : ι) : ι → w354910 L :=
  fun z => if z = x then a y else if z = y then a x else a z

open Classical in
theorem w542054 (hH : v690086.w416668 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m i₀ : ℕ) (F : ℕ → w263970 L) (a : ι → w354910 L) (x y : ι)
      (Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)) (τ : L ≃ₐ[ℚ] L) (j₁ : ℕ)
      (C : Type) [Fintype C] [DecidableEq C] (c₀ : C) (ul : C → 𝓞 L) (Fs : Finset (𝓞 L)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → x ≠ y → j₁ < E.w646443 →
      F (i₀ + 1) = Function.update (F i₀) τ (Function.update (F i₀ τ) j₁ (F i₀ τ j₁ + 1)) →
      (∀ τ' j, F (i₀ + 1) τ' j ≤ m) → a x = E.v500975 (F (i₀ + 1)) → a y = E.v500975 (F i₀) →
      (∃ e, Q = E.P ^ e) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) → E.v886155 m 0 Q →
      (∀ z, E.w323743 m (a z) (q z)) → E.w323743 m (a y) (q x) → E.w323743 m (a x) (q y) → E.w295295 X →
      Fs.card ≤ 2 → ul c₀ = 0 → Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C →
      (Fintype.card C : ℝ) ≤ E.sc.T → Function.Injective (fun v => E.p.1.ι (τ • ul v)) →
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) → (∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62) →
      ∃ D : v705012.w196957 E.w (w816080.depth E.sc m) E.g E.w229224 (w176697 x y) (∀ z : w176697 x y, w778835 E.w.D (q z.1))
          (w778835 E.w.D (q y)) (q x) (w508981 q x y) C E.S,
        D.w696289.X = X x ∧ D.Y = X y ∧ D.w696289.T₀ = (fun o (z : w176697 x y) => X z.1 o) ∧ D.w696289.T₁ = X y ∧
        D.w696289.w056814 = E.g.β ∧ D.w696289.τ = τ ∧ D.lo = E.w368455 j₁ ∧ D.hi = E.w368455 j₁ * Real.exp E.w348346 ∧
        D.c₀ = c₀ ∧ D.ul = ul ∧ D.F = Fs ∧ D.w340011 = w850857 m (E.v500975 (F (i₀ + 1))) ∧
        D.w117776 = w850857 m (E.v500975 (F i₀)) ∧
        D.w125775 = w850857 m (a x) + ∑ z : w176697 x y, w850857 m (a z.1) ∧
        (∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
          D.w623087 u (E.w158919 a q (Function.update X x (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o)))) ∧
        D.w060762 (E.w158919 (v776592 a x y) q X) := by
  intro κ
  obtain ⟨c₂, hc₂, w267844⟩ := w920300.v705012.w703640 hH
  refine ⟨c₂ + κ + 8, ?_⟩
  intro E w034648 ι _ _ m i₀ F a x y Q q _ X τ j₁ C _ _ c₀ ul Fs hι hm1 w677183 hmn hxy hj hF w115941 hax hay w891960 w255491
    hqz w910240 w604799 w971552 hfxy w513829 hFs w355501 w633204 w364377 hinj hneg w115161
  obtain ⟨hcR, hZc, -⟩ := w034648
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith
  have w179725 : ∀ k, k ≤ c₂ + κ + 8 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ w081952 hk).trans hZc
  have hZT : E.Z ≤ E.sc.T := by simpa using w179725 1 (by omega)
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (w037822 E).trans hZT
  have w426765 : (Fintype.card ι : ℝ) ≤ E.sc.T := hι.trans (w179725 κ (by omega))
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.sc.T := by
    calc (Fintype.card E.w.D : ℝ) * Fintype.card ι ≤ E.Z * E.Z ^ κ :=
          mul_le_mul (w037822 E) hι (Nat.cast_nonneg _) (by positivity)
      _ = E.Z ^ (κ + 1) := by ring
      _ ≤ E.sc.T := w179725 _ (by omega)
  have hn' : (w816080.depth E.sc m).n = m := w816080.w495889 hm1 hmn
  have w611030 : E.w.w451918 E.w229224 (w816080.depth E.sc m) E.g := E.w654594
  have w299640 : 2 ≤ E.w229224 := by omega
  have w950454 : c₂ ≤ E.w229224 := by omega
  have w195375 : 1 ≤ E.g.β := (one_le_pow₀ w857782).trans E.w654594.1.2.2.2.1
  have w814361 : 0 < E.g.β := by linarith
  have w320978 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have w691213 : (E.g.β * E.sc.T) ^ E.w229224 ≤ E.sc.lo := E.w654594.1.2.2.2.2.1
  have w206306 : 1 ≤ E.sc.lo := (one_le_pow₀ w320978).trans w691213
  have w053036 : E.sc.lo ≤ (E.Υ : ℝ) := by
    have h := E.w512968
    have hc : (E.Υ : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ E.υ := by
      unfold w541013.Υ w541013.P; push_cast; rfl
    rw [hc]
    nlinarith
  have w747623 : (1 : ℝ) ≤ E.Υ := w206306.trans w053036
  have w907708 : (E.g.β * E.sc.T) ^ E.w229224 ≤ (E.Υ : ℝ) ^ 2 := w691213.trans (w053036.trans (by nlinarith))
  have w597482 := w625194 E
  have w546741 : E.sc.Y ^ m * (E.g.β * E.sc.T) ^ E.w229224 ≤ Q :=
    (mul_le_mul_of_nonneg_left w907708 (pow_nonneg w597482 _)).trans w910240.1
  have w071167 : ∀ z, (Q : ℝ) ≤ q z := by
    intro z
    by_cases hz : z = x
    · rw [hz, w255491]; push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w747623)
    · rw [hqz z hz]
  have w240261 : ∀ z, (w816080.depth E.sc m).Y ^ (w816080.depth E.sc m).n * (E.g.β * (w816080.depth E.sc m).T) ^ E.w229224 ≤ q z ∧
      (Fintype.card E.w.D : ℝ) * Real.log (q z) ≤ (w816080.depth E.sc m).T := by
    intro z
    rw [hn']
    exact ⟨w546741.trans (w071167 z), (w604799 z).2.2.2.2.2⟩
  have w392077 : E.sc.T ^ E.w229224 ≤ (E.Υ : ℝ) ^ 2 :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) w195375) _).trans w907708
  have hN : (q y : ℝ) * (w816080.depth E.sc m).T ^ E.w229224 ≤ q x := by
    rw [hqz y hxy.symm, w255491]; push_cast
    exact mul_le_mul_of_nonneg_left w392077 (Nat.cast_nonneg _)
  have w408410 : ∀ z, w354910.w662836 E.g (w816080.depth E.sc m).n (a z) := fun z => by
    rw [hn']; exact (w604799 z).2.2.2.1
  have w777718 : ∀ j : ℕ, E.g.β ≤ E.w368455 j := w953305 E
  have hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ := by
    intro k μ; rw [hax, hay]; exact w067476 E hj hF k μ
  have w328243 : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      E.g.β / (w816080.depth E.sc m).T ^ 2 ≤ E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ∧
        E.g.β * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ := by
    intro k μ h
    rw [hax, hay] at h ⊢
    obtain ⟨hμ, h1⟩ := w177017 E hj hF h
    rw [h1, mul_one]
    exact ⟨div_le_self w814361.le (one_le_pow₀ w857782), (w777718 j₁).trans (w913774 E hμ).1⟩
  have heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ' := by
    intro τ' h; rw [hax, hay]; exact w259457 E hF h
  have w882551 : (Fintype.card (w378841 E.w q x y) : ℝ) ≤ Real.exp (w816080.depth E.sc m).T :=
    w688224 E w910240 hqz hι (w179725 _ (by omega))
  have w595072 : (Fintype.card (w778835 E.w.D (q y)) : ℝ) ≤ Real.exp (w816080.depth E.sc m).T :=
    w515253 (w604799 y).2.2.2.2.2
  let w696289 := w780768 E.w (w816080.depth E.sc m) E.g E.w229224 q X x y hxy a τ E.g.β w611030 w299640 hcard w408410 le_rfl
    (le_mul_of_one_le_right w814361.le (one_le_pow₀ w857782)) hint w328243 heq w513829 w882551 w595072 w240261 hN
  have w971163 : 0 < E.w368455 j₁ := by linarith [w777718 j₁]
  have w475534 : E.w368455 j₁ ≤ E.w368455 j₁ * Real.exp E.w348346 :=
    le_mul_of_one_le_right w971163.le (Real.one_le_exp (w391808 E).1.le)
  have hhi : E.w368455 j₁ * Real.exp E.w348346 ≤ E.g.β * (w816080.depth E.sc m).T ^ 2 := w518708 E hj hZT
  have w054873 : w696289.w875043 (E.w368455 j₁) (E.w368455 j₁ * Real.exp E.w348346) := by
    intro k μ h
    change (a x τ k μ : ℝ) - a y τ k μ ≠ 0 at h
    rw [hax, hay] at h
    exact w913774 E (w177017 E hj hF h).1
  have w221389 : (2 : ℝ) ≤ Fintype.card C := by
    have w821773 : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨c₀⟩
    have : Finite (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial (𝓞 L ⧸ RingHom.ker E.p.1.ι) := Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top _)
    have h1 := Finite.one_lt_card (α := 𝓞 L ⧸ RingHom.ker E.p.1.ι)
    have h2 : 2 ≤ Fintype.card C := by omega
    exact_mod_cast h2
  have w502249 : E.w368455 j₁ * Real.exp E.w348346 / E.w368455 j₁ ≤
      Fintype.card C * (1 - 1 / (w816080.depth E.sc m).T) := by
    rw [mul_div_cancel_left₀ _ w971163.ne']
    exact w511471 E w221389
  have w439192 : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x := by
    have w710631 : 8 * E.sc.T ^ 66 * E.g.β ≤ (E.g.β * E.sc.T) ^ E.w229224 := by
      have w024814 := pow_pos (by linarith : (0 : ℝ) < E.sc.T) 66
      have w376869 : 8 * E.sc.T ^ 66 ≤ E.sc.T ^ 67 := by rw [pow_succ]; nlinarith
      have hb : E.g.β ≤ E.g.β ^ 67 := le_self_pow₀ w195375 (by norm_num)
      calc 8 * E.sc.T ^ 66 * E.g.β ≤ E.sc.T ^ 67 * E.g.β ^ 67 :=
            mul_le_mul w376869 hb w814361.le (by positivity)
        _ = (E.g.β * E.sc.T) ^ 67 := by ring
        _ ≤ (E.g.β * E.sc.T) ^ E.w229224 := pow_le_pow_right₀ w320978 (by omega)
    rw [hqz y hxy.symm, w255491]; push_cast
    exact mul_le_mul_of_nonneg_left (w710631.trans w907708) (Nat.cast_nonneg _)
  obtain ⟨D, w231694, hDF, w797468, w096345, w394452, w331258⟩ := w267844 E.w229224 w950454 E.w (w816080.depth E.sc m) E.g w611030
    (w130799 x y) (w378841 E.w q x y) (w778835 E.w.D (q y)) (q x) (w510497 q x y) w696289 Fs hFs E.cp E.p E.S
    (E.w368455 j₁) (E.w368455 j₁ * Real.exp E.w348346) (w777718 j₁) w475534 hhi w054873 C w502249 c₀ ul w355501 w633204 w364377 hinj
    hneg w115161
  refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, w797468, w096345, w394452, w331258, hDF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w231694]; rfl
  · show D.w696289.U (.inr ()) = X y
    rw [w231694]; rfl
  · rw [w231694]; rfl
  · rw [w231694]; rfl
  · rw [w231694]; rfl
  · rw [w231694]; rfl
  · unfold v705012.w196957.w340011
    rw [w231694, hn', ← hax]
    rfl
  · unfold v705012.w196957.w117776
    rw [w231694, hn', ← hay]
    rfl
  · unfold v705012.w196957.w125775 v705012.w196957.w340011
    rw [w231694, hn']
    rfl
  · intro u hu
    have hU := w573425 E w513829 hxy u
    have hUx := hU x
    rw [Function.update_self] at hUx
    refine ⟨E.w.w623945 1 (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o), hUx.1.comp (w136914 (E.w.v072991 1)), ?_, ?_⟩
    · rw [w231694]
      exact w764683 E w513829 hxy u hu hd w439192
    · have h1 := w709554 E a q _ w426765 w604799 hU
      have h2 := w932732 E hm1 hmn hxy a (fun z => (w604799 z).2.2.2.1) h1
      have hV : (fun α : Option (w130799 x y ⊕ Unit) =>
          α.elim (E.w.w623945 1 (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o)) fun γ => E.w.w623945 1 (w696289.U γ)) =
          fun β => E.w.w623945 1 (Function.update X x (E.w.w425505 1 (X x) fun o => u * E.w.w623945 1 (X y) o)
            (w585325 x y hxy β)) := by
        funext α
        rcases α with _ | (γ | u')
        · simp [w585325]
        · simp [w585325, w696289, w780768, w097735, Function.update_of_ne γ.2.1]
        · cases u'; simp [w585325, w696289, w780768, w097735, Function.update_of_ne hxy.symm]
      rw [w231694]
      convert h2 using 2
      all_goals first | rfl | exact congrFun hV _
  · unfold v705012.w196957.w060762
    rw [w231694]
    have w168814 : ∀ z, E.w323743 m (v776592 a x y z) (q z) := by
      intro z
      unfold v776592
      split_ifs with hzx hzy
      · rw [hzx]; exact w971552
      · rw [hzy]; exact hfxy
      · exact w604799 z
    have w815779 : ∀ z, w369767 (X z) := fun z => w022412.w336399.w613329 E.w X w513829 z
    have h1 := w709554 E (v776592 a x y) q X w426765 w168814 w815779
    have h2 := w932732 E hm1 hmn hxy (v776592 a x y) (fun z => (w168814 z).2.2.2.1) h1
    have ha : w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, w696289.τ) (some (.inr ()), w696289.τ) =
        fun i => v776592 a x y (w585325 x y hxy i.1) i.2 := by
      funext p
      exact w456333 a hxy τ heq p
    have hV : w696289.V = fun β => E.w.w623945 1 (X (w585325 x y hxy β)) := by
      funext α
      rcases α with _ | (γ | u')
      · rfl
      · rfl
      · cases u'; rfl
    rw [ha]
    convert h2 using 2
    all_goals first | rfl | exact congrFun hV _

end w920300.w541013

end
