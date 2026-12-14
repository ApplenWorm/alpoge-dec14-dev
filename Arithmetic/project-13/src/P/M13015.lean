import P.M09190

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w405588

theorem w579604 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end w405588

theorem w496967 (h₁ : w704695) (h₂ : w181620) (h₃ : w848554)
    (h₄ : w491026)
    (h₅ : w838964) (h₆ : w272497) (h₇ : w384853) : w444034 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := w385978 (w080701.w702044 p) n (Sum.inl : ι → w203952 ι s) with hψ
  have w058584 : k ≤ k' := by omega
  have hd : (w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k).map ψ.toLinearMap ≤
      w271546 p (fun _ : w203952 ι s => n) (w080701.w702044 p) 1 k := by
    have := (h₂ p (w080701.w702044 p) ι (w203952 ι s) n Sum.inl 1 1 1 k zero_le_one
        (fun _ => by simp)).1
    simpa using this
  have hd' : (w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k).map ψ.toLinearMap ≤
      w271546 p (fun _ : w203952 ι s => n) (w080701.w702044 p) 1 k' :=
    hd.trans (w405588.w579604 p _ _ _ (by exact_mod_cast w058584))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C)
      (w317477 p (fun _ : w203952 ι s => n) (w080701.w702044 p))
      (w170455 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)) := fun i =>
    h₇ p ι (w203952 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (w080701.w702044 p) ι (w203952 ι s) κ (w464163 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : w203952 ι s => n) (w080701.w702044 p))
        (w170455 ρ u m i))
    w058584 hr
  have w428092 := h₁ p (w080701.w702044 p) ι (w203952 ι s) κ (w464163 κ s) Unit n k k' s ψ _ _ τ
      (w418742 τ) γ
    (fun j => γ j / 2) (fun j _ => w199037 p _ _ (X (u j)) ^ g j)
    (fun j _ => w199037 p _ _ (X (w903972 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ w793878 p n k' (w170455 ρ u m) (w903972 u s) g (w418742 τ)
        (fun j => γ j / 2) s :=
      w428092 (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (w080701.w702044 p) ι (w203952 ι s) n Sum.inl τ (w418742 τ) (1 / 2) (γ j)
        (by norm_num)
      (fun l => by simp [w418742]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (w199037 p _ _ (X (u j)) ^ g j) = w199037 p (fun _ : w203952 ι s => n) (w080701.w702044 p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : w903972 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [w903972, hj]
    rw [hb]
    refine h₄ p (w203952 ι s) (w464163 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩)
        (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [w170455]

end w439130.w906888.w735106.v105787

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 MvPolynomial NumberField v896959

private lemma w508464 {x t J L : ℝ} (w513829 : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem w008678 : w878352 := by
  intro F _ _ ι s J z u τ U V w513829 hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change w168457 (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change w168457 (U j) ≤ 1 / 4 * (2 * J)
      exact w508464 w513829 hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change w168457 (V j) ≤ 1 / 4 * (2 * J)
      exact w508464 w513829 hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end w439130.w906888.w735106.v105787

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 MvPolynomial NumberField v896959

namespace v665907

variable {F : Type} [Field F] [NumberField F]

theorem w779849 (x : 𝓞 F) : 0 ≤ w168457 x :=
  Real.log_nonneg (le_max_left _ _)

theorem w214858 : w168457 (0 : 𝓞 F) = 0 := by
  simp [w168457, house]

theorem w410022 : w168457 (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [w168457, h]

theorem w205132 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem w188559 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (w513829 : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : w837088 k Q J P) :
    w837088 (w368313 k) Q' (2 * J) (rename (Sum.inl : ι → w203952 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold w368313
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * w168457 x ≤ J → (Q' : ℝ) * w168457 x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * w168457 x ≤ Q * w168457 x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (w779849 x)
      linarith
    rcases w205132 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, w214858]; linarith

theorem w866285 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w)
    (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have w477127 : (X y * X w : MvPolynomial σ (𝓞 F)) =
      monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, w477127, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end v665907

open v665907 in
theorem w150684 : w455984 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ w513829 hρ hm i
  rcases i with i | j
  · refine ⟨w188559 hk hQ w513829 (ρ i) (hρ i).1, ?_⟩
    simp only [w170455, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [w170455, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold w368313; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold w368313; nlinarith
    · simp only [w170455, Sum.elim_inr]
      rcases w866285 (m j) (x := (Sum.inl (u j) : w203952 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, w410022]; linarith
      · rw [h, w214858]; linarith
    · simp [w170455, w751433, (hm j).1]

end w439130.w906888.w735106.v105787

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open NumberField

private theorem w291279 (a b : ℤ) : w439130.v023688 (a * b) ≤ w439130.v023688 a + w439130.v023688 b := by
  unfold w439130.v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem w534530 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    w370835 (x * y) ≤ w370835 x + w370835 y := by
  unfold w370835
  rw [map_mul, ← add_div]
  gcongr
  exact w291279 _ _

private theorem w552212 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α]
    (t : Finset α)
    (f : α → 𝓞 F) : w370835 (∏ i ∈ t, f i) ≤ ∑ i ∈ t, w370835 (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [w370835, w439130.v023688]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (w534530 _ _).trans (add_le_add le_rfl ih)

private theorem w861672 (k : ℕ) : (w368313 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [w368313]

theorem w942500 : w792571 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk w513829 hL w443195 hM w354958 hm
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w306636 : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, w167722⟩ := w443195 j hj
    obtain ⟨-, w766263, w463900, -⟩ := hm ⟨j, hj⟩
    have w167635 : w751433 z U V (w903972 u s j) = U ⟨j, hj⟩ := by simp [w903972, hj, w751433]
    rw [w167635]
    refine ⟨?_, w766263, div_nonneg hγ zero_le_two, ?_⟩
    · unfold w368313
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (w370835 (U ⟨j, hj⟩) / J) := by
        refine w167722.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (w370835 (U ⟨j, hj⟩) / (2 * J)) = g j * (w370835 (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [w861672, h3]
      linarith
  · have hsum : ∑ j, w370835 (m j) ≤ J := by
      calc ∑ j, w370835 (m j) ≤ ∑ _j : Fin s, Real.log (9 * w281795 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * w281795 F ^ 2) := by simp
        _ ≤ J := by
          by_cases w262360 : 0 ≤ Real.log (9 * w281795 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) w262360).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc w370835 (M * ∏ j, m j) ≤ w370835 M + ∑ j, w370835 (m j) :=
          (w534530 _ _).trans (add_le_add le_rfl (w552212 _ _))
      _ ≤ k * J + J := add_le_add w354958 hsum
      _ ≤ (w368313 k : ℝ) * (2 * J) := by
        rw [w861672]
        nlinarith [mul_nonneg (sub_nonneg.2 w578897) w513829.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 w578897) (sub_nonneg.2 w578897)) w513829.le]

end w439130.w906888.w735106.v105787

end

end
