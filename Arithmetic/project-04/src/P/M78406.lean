import P.M23729
import P.M55727
import P.M32105
import P.M76987

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module Height

namespace w439130.w733592.w244784

open w753478

theorem w427006 {K F : Type} [Field K] [Field F] (z : v294081 K F) {ι : Type} (s : Finset ι)
    (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    (∏ i ∈ s, x i) ∈ z.A ∧ z.val (∏ i ∈ s, x i) = ∏ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [z.A.one_mem], by simp [v511997 z]⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨z.A.mul_mem (hx i) ih.1, by rw [v939105 z (hx i) ih.1, ih.2]⟩

theorem w713358 {k K ι : Type} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    (g : ι → K) (hg : ∀ i, g i ∈ E) (h : MvPolynomial ι ℤ) : aeval g h ∈ E := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact E.intCast_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hg i)

theorem w228978 {H FS w595186 X Sc w687485 w268332 L ε m M₁ w040329 C₁ C₂ cs s p d : ℝ} (hH : 0 ≤ H) (hSc : 0 ≤ Sc)
    (w421401 : 0 ≤ w687485) (w236722 : 0 ≤ w268332) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hm : 0 ≤ m) (hM : 0 ≤ M₁)
    (hcx : 0 ≤ w040329) (hcs : 0 ≤ cs) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (h1 : H ≤ m * FS + C₁ * (d + Sc + w268332)) (h2 : FS ≤ w595186 + 2 * w687485)
    (h3 : w595186 ≤ ε * X + C₂ * (1 + L)) (h4 : X ≤ M₁ * w040329 * (d + p * H + w687485))
    (h5 : Sc ≤ s * cs * (d + w687485)) (hκ : m * ε * M₁ * w040329 * p ≤ 1 / 2) :
    H ≤ 2 * (m * ε * M₁ * w040329 * (d + 1) + m * |C₂| + 2 * m + |C₁| * (d + s * cs * (d + 1) + 1)) *
      (1 + L + w687485 + w268332) := by
  have e1 : C₁ * (d + Sc + w268332) ≤ |C₁| * (d + Sc + w268332) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : C₂ * (1 + L) ≤ |C₂| * (1 + L) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have w694113 : ε * X ≤ ε * (M₁ * w040329 * (d + p * H + w687485)) := mul_le_mul_of_nonneg_left h4 hε
  have w033666 : m * FS ≤ m * (ε * (M₁ * w040329 * (d + p * H + w687485)) + |C₂| * (1 + L) + 2 * w687485) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have w574061 : |C₁| * Sc ≤ |C₁| * (s * cs * (d + w687485)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have w727708 : m * ε * M₁ * w040329 * p * H ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right hκ hH
  have w586233 : H ≤ 2 * (m * ε * M₁ * w040329 * (d + w687485) + m * |C₂| * (1 + L) + 2 * m * w687485 +
      |C₁| * (d + s * cs * (d + w687485) + w268332)) := by linarith
  have hQ : 1 ≤ 1 + L + w687485 + w268332 := by linarith
  have w087246 : d ≤ d * (1 + L + w687485 + w268332) := le_mul_of_one_le_right hd hQ
  have w105579 : d + w687485 ≤ (d + 1) * (1 + L + w687485 + w268332) := by linarith
  have f1 : m * ε * M₁ * w040329 * (d + w687485) ≤ m * ε * M₁ * w040329 * ((d + 1) * (1 + L + w687485 + w268332)) :=
    mul_le_mul_of_nonneg_left w105579 (by positivity)
  have f2 : m * |C₂| * (1 + L) ≤ m * |C₂| * (1 + L + w687485 + w268332) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w207706 : 2 * m * w687485 ≤ 2 * m * (1 + L + w687485 + w268332) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have w816711 : s * cs * (d + w687485) ≤ s * cs * ((d + 1) * (1 + L + w687485 + w268332)) :=
    mul_le_mul_of_nonneg_left w105579 (by positivity)
  have w337210 : |C₁| * (d + s * cs * (d + w687485) + w268332) ≤
      |C₁| * ((d + s * cs * (d + 1) + 1) * (1 + L + w687485 + w268332)) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  linarith

theorem w575994 {h H Y w687485 w268332 L A C₃ p d : ℝ} (hY : Y ≤ p * H + w687485)
    (hH : H ≤ 2 * A * (1 + L + w687485 + w268332)) (hh : h ≤ C₃ * (d + Y)) (w597482 : 0 ≤ Y) (hp : 0 ≤ p)
    (hd : 0 ≤ d) (w421401 : 0 ≤ w687485) (w236722 : 0 ≤ w268332) (hL : 0 ≤ L) :
    h ≤ |C₃| * (d + 2 * p * A + 1) * (1 + L + w687485 + w268332) := by
  have hQ : 1 ≤ 1 + L + w687485 + w268332 := by linarith
  have e1 : C₃ * (d + Y) ≤ |C₃| * (d + Y) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : p * H ≤ p * (2 * A * (1 + L + w687485 + w268332)) := mul_le_mul_of_nonneg_left hH hp
  have w694113 : d ≤ d * (1 + L + w687485 + w268332) := le_mul_of_one_le_right hd hQ
  have w033666 : d + Y ≤ (d + 2 * p * A + 1) * (1 + L + w687485 + w268332) := by linarith
  have w574061 : |C₃| * (d + Y) ≤ |C₃| * ((d + 2 * p * A + 1) * (1 + L + w687485 + w268332)) :=
    mul_le_mul_of_nonneg_left w033666 (abs_nonneg _)
  linarith

end w439130.w733592.w244784

namespace w439130.w733592

open w244784 w753478

theorem w670616 : w698835 := by
  classical
  intro frames w120204 w310331 w636613 k K _ _ _ _ Y Δ p m r τ f t hk ht hΔ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨w029106, hg⟩ := w546738 Δ hΔ
  obtain ⟨hτ, w741467, -⟩ := w120204 k K Y Δ p m τ f hΔ
  obtain ⟨D, r', u, G₁, w976208, S, C₁, hD, hu, w008184, w845738⟩ := w310331 k K Y Δ p m τ f hΔ
  set E := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  set w975244 : Fin r → K := fun l => algebraMap k K (t l) with w858620
  set gt : Fin p ⊕ Fin r → K :=
    Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l)
  have hfE : ∀ i, f i ∈ E := fun i => IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)
  have w029414 : ∀ a : k, algebraMap k K a ∈ E := fun a => E.algebraMap_mem a
  have w846707 : ∀ l, w975244 l ≠ 0 := fun l => (map_ne_zero _).mpr (ht.1.ne_zero l)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases w029106 (fun l hl => ?_) i
    exact hg.ne_zero l (by simp [hl])
  obtain ⟨P, ι, t₀, ext, w270617, w153145, ht₀, w855606⟩ := w149267 hk t ht τ f hτ w741467 hfne D hD
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => (hu β).1 (by
    unfold v882934
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])
  have hmem : ∀ β i, ∃ y, ι y = u β i :=
    fun β i => RingHom.mem_range.mp (w270617 _ (w008184 _ ((hu β).2 i)))
  choose w087680 w281942 using hmem
  have w513829 : ∀ β, ι (P.w965591 (ext (w087680 β))) * ∏ l, w975244 l = v882934 D (u β) := fun β => by
    have e : (fun i => ι (w087680 β i)) = u β := funext (w281942 β)
    have := (w855606 (w087680 β)).2.2
    rwa [e] at this
  have w539760 : ∀ β j, ext (w087680 β) j ≠ 0 := by
    intro β j h
    rcases (w855606 (w087680 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
    · exact hu0 β i (by rw [← w281942, hi, h, map_zero])
    · exact w846707 l (by rw [w858620]; dsimp only; rw [← ht₀, hl, h, map_zero])
  have w065034 : ∀ β, P.w965591 (ext (w087680 β)) ≠ 0 :=
    fun β h => (hu β).1 (by rw [← w513829 β, h, map_zero, zero_mul])
  obtain ⟨h₁, w176785, -, hS⟩ := w636613 K (Fin r) w975244 (S.image (algebraMap k K)) (by
    intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
    exact w583663 t ht c)
  have halg : ∀ y ∈ E, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range gt)) y :=
    fun y hy => w200843 t ht τ f hτ w741467 hg hy
  obtain ⟨h₂, w650551, -, hX⟩ :=
    w636613 K (Fin p ⊕ Fin r) gt (Finset.univ.image fun i => ι (P.x i)) (by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact halg _ (w153145 _))
  set ε : ℝ := 1 / (2 * (m * (P.M + 1) * |w650551| * p + 1)) with w262948
  have hε : 0 < ε := by positivity
  have hκ : m * ε * (P.M + 1) * |w650551| * p ≤ 1 / 2 := by
    have e : m * ε * (P.M + 1) * |w650551| * p =
        (m * (P.M + 1) * |w650551| * p) / (2 * (m * (P.M + 1) * |w650551| * p + 1)) := by
      rw [w262948]
      ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r') (fun β => ext (w087680 β)) w539760 w065034 ε hε
  have w101094 : ∀ i, gt i ∈ E := by
    rintro (l | l)
    · exact E.div_mem (hfE _) (hfE _)
    · exact w029414 _
  obtain ⟨w886231, hGE, m₁, m₂, m₃, m₄, w825593, w321962, w572567, w376603, w024475, w145494, w470879, m₁₂, w725719, w451649⟩ :
      ∃ G : Finset K, (∀ a ∈ G, a ∈ E) ∧ (∀ i, f i / f 0 ∈ G) ∧ (∀ i, f i ∈ G) ∧ (f 0)⁻¹ ∈ G ∧
        w976208 ⊆ G ∧ (∀ β i, (u β i)⁻¹ ∈ G) ∧ (∀ β, v882934 D (u β) ∈ G) ∧
        (∀ β, (v882934 D (u β))⁻¹ ∈ G) ∧ (∀ β, ι (P.w965591 (ext (w087680 β))) ∈ G) ∧
        (∀ l, w975244 l ∈ G) ∧ (∀ l, (w975244 l)⁻¹ ∈ G) ∧ (∀ c ∈ S, algebraMap k K c ∈ G) ∧
        ((aeval w975244 h₁)⁻¹ ∈ G ∧ (aeval gt h₂)⁻¹ ∈ G) ∧ (∀ i, ι (P.x i) ∈ G) ∧
        ∀ g ∈ G₂, ι g ∈ G := by
    let U : Finset K := Finset.univ.image (fun i => f i / f 0) ∪ Finset.univ.image f ∪
      {(f 0)⁻¹} ∪ w976208 ∪ (Finset.univ.image fun βi : Fin r' × Fin p => (u βi.1 βi.2)⁻¹) ∪
      (Finset.univ.image fun β => v882934 D (u β)) ∪
      (Finset.univ.image fun β => (v882934 D (u β))⁻¹) ∪
      (Finset.univ.image fun β => ι (P.w965591 (ext (w087680 β)))) ∪ Finset.univ.image w975244 ∪
      (Finset.univ.image fun l => (w975244 l)⁻¹) ∪ S.image (algebraMap k K) ∪
      {(aeval w975244 h₁)⁻¹, (aeval gt h₂)⁻¹} ∪ (Finset.univ.image fun i => ι (P.x i)) ∪ G₂.image ι
    refine ⟨U, ?_⟩
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun i => by simp, fun i => by simp, by simp, fun x hx => by simp [hx],
      fun β i => ?_, fun β => by simp, fun β => by simp, fun β => by simp, fun l => by simp,
      fun l => by simp, fun c hc => ?_, by simp, fun i => by simp, fun g hg => ?_⟩
    rotate_left
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <|
        Or.inl <| Or.inr ⟨(β, i), rfl⟩
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨c, hc, rfl⟩
    · exact Or.inr ⟨g, hg, rfl⟩
    intro a ha
    simp only [or_assoc] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | ha | ⟨βi, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ | ⟨β, rfl⟩ |
      ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨c, -, rfl⟩ | rfl | rfl | ⟨i, rfl⟩ | ⟨y, -, rfl⟩
    · exact E.div_mem (hfE _) (hfE _)
    · exact hfE _
    · exact E.inv_mem (hfE _)
    · exact w008184 _ ha
    · exact E.inv_mem (w008184 _ ((hu _).2 _))
    · rw [← w513829]; exact E.mul_mem (w153145 _) (E.prod_mem fun l _ => w029414 _)
    · rw [← w513829]; exact E.inv_mem (E.mul_mem (w153145 _) (E.prod_mem fun l _ => w029414 _))
    · exact w153145 _
    · exact w029414 _
    · exact E.inv_mem (w029414 _)
    · exact w029414 _
    · exact E.inv_mem (w713358 E w975244 (fun l => w029414 _) h₁)
    · exact E.inv_mem (w713358 E gt w101094 h₂)
    · exact w153145 _
    · exact w153145 _
  obtain ⟨h₃, C₃, -, hfin⟩ := w636613 K (Fin p ⊕ Fin r) gt w886231 fun a ha => halg a (hGE a ha)
  refine ⟨G₁, insert (aeval gt h₃)⁻¹ w886231, fun i => Finset.mem_insert_of_mem (m₁ i), fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨|C₃| * (d + 2 * p * (m * ε * (P.M + 1) * |w650551| * (d + 1) + m * |C₂| + 2 * m +
    |C₁| * (d + S.card * |w176785| * (d + 1) + 1)) + 1), fun F _ _ z T hd w554030 hG₀ hq w926297 a ha => ?_⟩
  have hA : ∀ a ∈ w886231, a ∈ z.A := fun a h => hG₀ a (Finset.mem_insert_of_mem h)
  have w589805 : (aeval gt h₃)⁻¹ ∈ z.A := hG₀ _ (Finset.mem_insert_self _ _)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA _ (m₂ i)
  have w319232 : (f 0)⁻¹ ∈ z.A := hA _ m₃
  have htA : ∀ l, w975244 l ∈ z.A := fun l => hA _ (w024475 l)
  have w348573 : ∀ l, (w975244 l)⁻¹ ∈ z.A := fun l => hA _ (w145494 l)
  have w840078 : ∀ i, gt i ∈ z.A := by
    rintro (l | l)
    · exact hA _ (m₁ l.succ)
    · exact htA l
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  obtain ⟨a', b', hH⟩ := w845738 F z T w554030 (fun a h => hA a (m₄ h)) w926297
  have w668223 : ∀ β, ι (P.w965591 (ext (w087680 β))) ∈ z.A := fun β => hA _ (w376603 β)
  have w596599 := w328724 (fun β => z.val (v882934 D (u β)))
    (fun β => z.val (ι (P.w965591 (ext (w087680 β))))) (fun β i => z.val (u β i))
    (fun β j => z.val (ι (ext (w087680 β) j))) (fun l => z.val (w975244 l))
    (fun l => v422543 z (w846707 l) (htA l) (w348573 l))
    (fun β => v422543 z (hu β).1 (hA _ (w321962 β)) (hA _ (w572567 β)))
    (fun β i => v422543 z (hu0 β i) (hA _ (m₄ ((hu β).2 i))) (hA _ (w825593 β i)))
    (fun β => by
      rw [← w513829 β, v939105 z (w668223 β) (w427006 z Finset.univ w975244 htA).1,
        (w427006 z Finset.univ w975244 htA).2])
    (fun β j => by
      rcases (w855606 (w087680 β)).2.1 j with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact Or.inl ⟨i, by rw [← w281942, hi]⟩
      · exact Or.inr ⟨l, by rw [← hl, ht₀]⟩) a' b'
  have w737560 := hC₂ F hd (pull ι z) (fun g hg => show ι g ∈ z.A from hA _ (w451649 g hg))
    (fun q => by change ι (q : P.K) ∈ z.A; rw [map_ratCast]; exact hq q) a' b'
  simp only [w945483] at w737560
  have w961853 : z.val (f 0) * z.val (f 0)⁻¹ = 1 := by
    rw [← v939105 z (hfA 0) w319232, mul_inv_cancel₀ w029106, v511997]
  set H := logHeight fun i => z.val (f i)
  have hgh : ∀ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ H := fun l => by
    have w247319 : z.val (f l.succ / f 0) = z.val (f l.succ) / z.val (f 0) := by
      rw [div_eq_mul_inv, v939105 z (hfA _) w319232, eq_div_iff (left_ne_zero_of_mul_eq_one w961853),
        mul_assoc, mul_comm (z.val (f 0)⁻¹), w961853, mul_one]
    rw [w247319, logHeight₁_div_eq_logHeight]
    have : ![z.val (f l.succ), z.val (f 0)] = (fun i => z.val (f i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  set w687485 := ∑ l, logHeight₁ (z.val (w975244 l))
  have hY : ∑ i, logHeight₁ (z.val (gt i)) ≤ p * H + w687485 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ l : Fin p, logHeight₁ (z.val (f l.succ / f 0)) ≤ ∑ _l : Fin p, H :=
      Finset.sum_le_sum fun l _ => hgh l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact add_le_add h1 le_rfl
  have w597482 : 0 ≤ ∑ i, logHeight₁ (z.val (gt i)) :=
    Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have w421401 : 0 ≤ w687485 := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have w755456 : logHeight (fun i => z.val (ι (P.x i))) ≤ (P.M + 1) * |w650551| * (d + p * H + w687485) := by
    refine (w243799 _).trans ?_
    have hi : ∀ i, logHeight₁ (z.val (ι (P.x i))) ≤ |w650551| * (d + p * H + w687485) := fun i => by
      have := hX F z w840078 (hA _ m₁₂.2) (ι (P.x i))
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        (hA _ (w725719 i))
      rw [hdR] at this
      refine this.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have w773264 : ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ S.card * |w176785| * (d + w687485) := by
    have hi : ∀ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) ≤ |w176785| * (d + w687485) := fun c hc => by
      have := hS F z htA (hA _ m₁₂.1) (algebraMap k K c)
        (Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hc)))
        (hA _ (w470879 c hc))
      rw [hdR] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have w262360 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  rw [hdR] at hH
  have habs := w228978 (logHeight_nonneg _) (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) w421401
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) w262360 hε.le (Nat.cast_nonneg m)
    (by positivity) (abs_nonneg w650551) (abs_nonneg w176785) (Nat.cast_nonneg _) (Nat.cast_nonneg d) hH w596599
    w737560 w755456 w773264 hκ
  have w741467 := hfin F z w840078 w589805 a (Finset.mem_insert.mp ha) (hG₀ a ha)
  rw [hdR] at w741467
  have := w575994 hY habs w741467 w597482 (Nat.cast_nonneg p) (Nat.cast_nonneg d) w421401
    (Finset.sum_nonneg fun c _ => zero_le_logHeight₁ _) w262360
  convert this using 1

end w439130.w733592
