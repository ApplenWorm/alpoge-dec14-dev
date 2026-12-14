import P.M36082
import P.M41888
import P.M87936
import P.M42664

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module Height

namespace w439130.w733592.w254250

theorem w505651 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : v827334 k K} {Δ : w546665 Y} {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (h : Δ.w778047 m τ f) : f 0 ≠ 0 := by
  intro h0
  exact h.2.1.1 (by simp [v440608, h0])

theorem w441119 (E : Type) [Field E] [NumberField E] : 0 ≤ Real.log |(discr E : ℝ)| := by
  apply Real.log_nonneg
  have := discr_ne_zero E
  exact_mod_cast Int.one_le_abs this

end w439130.w733592.w254250

namespace w439130.w733592

open w254250 w726078

theorem w589200 : w095685 := by
  intro w031609 w389407 alg rel w405061 k K _ _ _ _ Y Δ p m e τ f q c hk w423081 hc hq
  classical
  have w029106 : f 0 ≠ 0 := w505651 w423081
  obtain ⟨r, t, ht⟩ := w951753 hk
  obtain ⟨w265480, w400965, w736210, hrel⟩ := rel k K Y Δ p m r τ f t hk ht w423081
  let w740717 : Finset K := w265480 ∪ w265480.image (·⁻¹) ∪ w400965 ∪ Finset.univ.image (fun i => (Y.x i)⁻¹)
  obtain ⟨w979360, g1, w417284, w882874, w167635⟩ := w389407 k K Y w740717
  refine ⟨w979360 * q 0, g1 + e, w417284.mul (hq 0).1, ?_, ?_⟩
  · rw [map_mul, (hq 0).2]
    exact mul_ne_zero w882874 (mul_ne_zero hc w029106)
  intro F _ _ T hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have w133356 := w069797 hk hF
  obtain ⟨r', t', ht'⟩ := w951753 w133356
  obtain ⟨h, w757551, w767044, hA⟩ := alg F (Fin r') t' (T ∪ Finset.univ.image (fun i => algebraMap k F (t i)))
    (fun a _ => v248178 ht' a)
  choose w230289 w050874 using hrel
  let B : ℕ → ℝ := fun d => max w757551 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (w230289 d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ w400965} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := w405061 F ι r' t' C w133356 ht'
  have w815772 : ∀ i : Fin p, f i.succ / f 0 ∈ w400965 := fun i => w736210 i.succ
  refine (hfin.image (fun σ i => σ (Sum.inl ⟨f i.succ / f 0, w815772 i⟩))).subset ?_
  rintro v ⟨y, hyp, w312585, w880821, w573381⟩
  rw [map_mul] at w312585
  have w435335 : aeval y w979360 ≠ 0 := left_ne_zero_of_mul w312585
  have w240914 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul w312585
  obtain ⟨s, w941848, hsk, hsx⟩ := w167635 F y hyp w435335
  have hy0 : y 0 ≠ 0 := by
    intro h0
    apply hyp.1
    funext i
    rw [(hsx i).2, h0, zero_mul, Pi.zero_apply]
  have w793207 : ∀ a ∈ w265480, a ∈ s.A ∧ a⁻¹ ∈ s.A := fun a ha =>
    ⟨w941848 a (by simp [w740717, ha]), w941848 _ (by
      simp only [w740717, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))⟩
  have w257063 : ∀ a ∈ w400965, a ∈ s.A := fun a ha => w941848 a (by simp [w740717, ha])
  have w852013 : ∀ i, (Y.x i)⁻¹ ∈ s.A := fun i => w941848 _ (by simp [w740717])
  have w566506 : ∀ j, aeval y (q j) = y 0 ^ e * s.val (c * f j) := fun j => by
    rw [← (hq j).2]
    exact (w613453 s hsk Y.x y hsx (hq j).1).2
  have w669221 : ∀ j, c * f j ∈ s.A := fun j => by
    rw [← (hq j).2]
    exact (w613453 s hsk Y.x y hsx (hq j).1).1
  let σ : ι → F := fun
    | Sum.inl a => s.val a.1
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => algebraMap k F (t i)
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro E _ _ π hπ w806829 w207997 i
    have hL := w441119 E
    set L := Real.log |(discr E : ℝ)|
    set d := finrank ℚ E
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := w207997 (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ w757551 * (d + H) → X ≤ B d * (1 + L + H) := by
      intro X hX
      have h1 : w757551 * (d + H) ≤ max w757551 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + L + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right w757551 0)
      calc X ≤ max w757551 0 * (d + H) := hX.trans h1
        _ ≤ max w757551 0 * ((d + 1) * (1 + L + H)) := h3
        _ = B d * (1 + L + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image (fun i => algebraMap k F (t i)), a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + L + H) := fun a ha w026964 =>
      hB _ (hA E π w806829 hinv a (Set.mem_insert_of_mem _ ha) w026964)
    have hBC : B d * (1 + L + H) ≤ C d * (1 + L + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have w108892 : ∀ c ∈ T, c ∈ π.A := fun c hc => w207997 (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := w050874 d E (comp π s) (T.image π.val) rfl
        (fun a ha => w155984 hπ (w793207 a ha).1 (w793207 a ha).2)
        (fun a ha => w585182.2 ⟨w257063 a ha, w207997 (Sum.inl ⟨a, ha⟩)⟩) (w746864 hπ hsk)
        (fun w hw => w589676 w031609 Δ s hπ y T hsk hsx hy0 w852013 w108892 w880821 w
          (fun c hc => hw _ (Finset.mem_image_of_mem _ hc))) a ha
      simp only [w939580, hsk] at key
      have hS1 : ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) ≤ r * (B d * (1 + L + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (algebraMap k F (t i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (w207997 (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + L + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (w108892 c hc)
        simpa using this
      have hW : 1 + L ≤ 1 + L + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + L + H) := by nlinarith
      have hS : 0 ≤ 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val a)) ≤ w230289 d * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (w230289 d) 0 * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (w230289 d) 0 * ((1 + (r + T.card) * B d) * (1 + L + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (w230289 d) 0 * (1 + (r + T.card) * B d) * (1 + L + H) := by ring
        _ ≤ C d * (1 + L + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (w207997 (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (w207997 (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA E π w806829 hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · funext i
    have h1 := w573381 i
    rw [w566506, w566506] at h1
    have hmem : f i.succ / f 0 ∈ s.A := w257063 _ (w815772 i)
    have h2 : c * f i.succ = c * f 0 * (f i.succ / f 0) := by field_simp
    rw [h2, v939105 s (w669221 0) hmem] at h1
    have w713276 : y 0 ^ e * s.val (c * f 0) ≠ 0 := by
      rw [← w566506]
      exact w240914
    exact mul_right_cancel₀ w713276 (by rw [h1]; ring)

end w439130.w733592
