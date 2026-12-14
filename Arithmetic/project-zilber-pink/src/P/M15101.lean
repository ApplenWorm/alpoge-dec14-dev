import P.M08742
import P.M88843
set_option autoImplicit false

noncomputable section
namespace w228282.G
open Matrix Complex w810138
open w810138.w994896 (w864701 L w744042 w902096 w447294 w101995 w792351 w306342 w654583 w684624 v054026 w871141 w646542 w091238 w545402 w862089 w335355 w353593 w943200 w488775 w603971 w184759 w911025)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : w300491 (g + r)} {u : ℕ → v460876 (g + r) ℤ}
variable {B : Submodule ℚ (w772616 g r ℚ)} {L₀ 𝔲 : Sub r}

theorem w638988 (c : ℚ) (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ) :
    w624511 (v083616 (v602622 c a v S)) = w994896.w209888 (J (Fin g) ℤ) c (v083616 a) (v083616 v) (v083616 S) := by
  have : w624511 (v602622 c a v S) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) := by rw [v602622, w683382, w790310]
  refine (congrArg v083616 this).trans ?_
  rw [w994896.w209888, ← w183088]
  ext (i | i | i) (j | j | j) <;> simp [v083616, mul_apply, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]
theorem w152157 {X : ℕ → v460876 (g + r) ℂ} (h : w488775 fun K => w624511 (X K)) : w488775 X := by
  have := h.w942729 (fun i _ => (w694113 g r).symm i) fun _ j => (w694113 g r).symm j
  simp only [w624511, submatrix_apply, Equiv.apply_symm_apply] at this; exact this
theorem w064544 (c : ℚ) {a : ℕ → v460876 g ℚ} {v : ℕ → w772616 g r ℚ} {S : ℕ → w599178 r ℚ} (h1 : w488775 fun K => v083616 (a K))
    (h2 : w488775 fun K => v083616 (v K)) (h3 : w488775 fun K => v083616 (S K)) : w488775 fun K => v083616 (v602622 c (a K) (v K) (S K)) := by
  have := (w994896.w178098 h1 h2 (h2.T.mul (w994896.w741317 fun _ => J (Fin g) ℤ)).v480196 h3).add
    (w377508 (fromBlocks 0 0 0 (fromBlocks ((-c - 1) • 1) 0 0 ((c - 1) • 1))))
  refine w152157 ((congrArg w488775 (funext fun K => ?_)).mpr this)
  rw [w638988, w994896.w209888]
  generalize -((v083616 (v K))ᵀ * w871141 (J (Fin g) ℤ)) = q
  ext (i | i | i) (j | j | j) <;> simp [w101995, v083616, one_apply, apply_ite (Rat.cast : ℚ → ℂ)] <;> split_ifs <;> simp
theorem w468927 {R : Type} [Ring R] {P E A G E' d : R} (h : G * E' = A * G) :
    P * E - A * P = (P - G * d) * E - A * (P - G * d) + G * (d * E - E' * d) := by
  rw [mul_sub G, ← mul_assoc G E', h]; noncomm_ring
theorem w755921 (l1 : v804937) (w079641 : v972529) (w285968 : w129794) (w485162 : w814132) (w002667 : w645496.w914779) (w391106 : w573373) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (hF : w811979)
    (w747348 : w971503) (m : w219914 σ T T' u) (s : w681938 𝔲 T B L₀) : ∃ β B', v879467 β ∧ v918804 (w913766 β T') = v918804 T' ∧ w681938 𝔲 (w913766 β T') B' L₀ ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ w851932 (fun K => v083616 β * w871141 (u K)) (v537254 (mk true (w810138.v804134 (v918804 T)) B L₀))
        (v537254 (mk true (w810138.v804134 (v918804 T')) B' L₀)) := by
  obtain ⟨b₀, c₀, B', 𝒯, b, c, d, h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179, w206190, h12⟩ := w994896.w755921 (w335355 l1 m.pure.src)
    (w335355 l1 m.pure.tgt) (w029595 hF m.pure.src) (w029595 hF m.pure.tgt) (w382937 w747348 m) ((w894543 g r).1 _ m.src).2.1
    ((w894543 g r).1 _ m.tgt).2.1 (by rw [w994896.w879750]; exact ((l1 g).1 _ m.pure.src).2.2.1) w994896.w851439.symm s.1.2.1 s.1.2.2.2
    (fun x hx => by
      have := ((w285968 g).2.2.2.2 _ m.pure.src).1.2.2
      generalize w040329 (v918804 T) = Y at this
      induction this using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact Submodule.subset_span ⟨_, s.1.2.2.1 y hy x hx, w994896.w700150 _ _⟩
      | zero => rw [Matrix.zero_mul]; exact zero_mem _
      | add x y _ _ p q => rw [Matrix.add_mul]; exact add_mem p q
      | smul t x _ p => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ p) s.2.2.1 s.2.2.2
  obtain ⟨-, a2, a3, w560602⟩ := w828416 w079641 w894543 m.tgt (one_mem _) b₀ h1
  rw [((w079641 g).2.2.1 _).1] at a2
  rw [w501138, Matrix.one_mul] at a3 w560602
  have t' : w279396 (w810138.v804134 (v918804 T')) B' L₀ := ⟨((w285968 g).2.2.2.2 _ m.pure.tgt).1.2.1, s.1.2.1,
    fun a ha => h4 a (w533483 w285968 m.pure.tgt h3 a ha), h5⟩
  refine ⟨_, B', w160631 w066881 b₀ h1, a2, ⟨a2.symm ▸ t', s.2.1, ?_, w560602.symm ▸ h7⟩, h2, fun A hA => ?_⟩
  · rw [w211988 (a3.trans (show _ = v708981 (w340883 T' + w343542 b₀) by ext; simp [v708981, w343542, v083616]))]; exact w911673
  obtain ⟨t, a, ha, x, hx, S, hS, rfl⟩ := (w581087 m1 s.1).1 hA
  obtain ⟨a', p1, p2, w042049⟩ := w255174 w285968 w485162 w002667 w391106 m.pure a ha
  obtain ⟨x', k, w087246, w105579, w358612⟩ := h12 x hx
  have c1 := fun K => w879544 w066881 (b K) (c K) t (t'.1 _ (w910817 (p1 K))) (x' K) ((k K : ℚ) • S)
  have c2 : ∀ K, v453658 1 (b K) (c K) * v453658 1 (-b K) (-c K) = 1 := fun K => by
    rw [(((w066881 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((w066881 g r).1 ℚ).2.1]; simp [w601501]
  have n1 : ∀ {a b : Type} (X : Matrix a b ℚ), v083616 (-X) = -v083616 X := fun X => by ext; simp [v083616]
  have w774495 : ∀ {b : ℕ → w772616 g r ℚ} {c : ℕ → w599178 r ℚ}, (w488775 fun K => v083616 (b K)) → (w488775 fun K => v083616 (c K)) →
      w488775 fun K => v083616 (v453658 1 (b K) (c K)) := fun p q => w152157 (by simp only [w458292]; exact w994896.w599064 (w377508 1) p q)
  have w427540 := ((w774495 w004267 w754179).mul (w064544 t p2 w105579 (S := fun K => (k K : ℚ) • S)
    (by simp only [w315169, Rat.cast_intCast]; exact (w377508 S).v298397 k))).mul
      (w774495 (b := fun K => -b K) (c := fun K => -c K) (by simp only [n1]; exact w004267.v480196) (by simp only [n1]; exact w754179.v480196))
  simp only [← w728465, c1] at w427540
  simp only [mul_assoc, c2, mul_one] at w427540
  have w085426 := fun K => t'.2.2.1 _ (w910817 (p1 K)) _ (w376869 K).1
  refine ⟨_, fun K => (w581087 m1 t').2 ⟨t, _, p1 K, _, add_mem (sub_mem (w087246 K) (w085426 K)) (B'.smul_mem t (w376869 K).1), _,
    add_mem (sub_mem (add_mem (L₀.smul_mem _ hS) (t'.2.2.2 _ (w376869 K).1 _ (w087246 K)))
      (L₀.smul_mem _ (t'.2.2.2 _ (w376869 K).1 _ (w085426 K))))
      (L₀.smul_mem _ (w376869 K).2), rfl⟩, w427540, ?_⟩
  have w926895 : w943200 fun K => v083616 (v453658 1 b₀ c₀) * w871141 (u K) - v083616 (v453658 1 (b K) (c K)) * reindex (w694113 g r) (w694113 g r) (w871141 (d K)) :=
    w964578 (w206190.congr fun K _ => (w654697 _ _ _ _).trans (by
      rw [w458292, w458292, w790310, w501138]; rfl))
  have E2 : w943200 fun K => reindex (w694113 g r) (w694113 g r) (w871141 (d K)) * v083616 (v602622 t a x S) -
      v083616 (v602622 t (a' K) (x' K) ((k K : ℚ) • S)) * reindex (w694113 g r) (w694113 g r) (w871141 (d K)) :=
    w964578 ((w358612 t (v083616 a) (fun K => v083616 (a' K)) (v083616 S) (by simp only [← w603103]; exact w042049)).congr fun K _ =>
      (w654697 _ _ _ _).trans (by rw [w638988, w638988, w790310, w315169, Rat.cast_intCast]; rfl))
  refine (((w926895.mul (w377508 (v602622 t a x S))).v121055 (w427540.w998765 w926895)).add ((w774495 w004267 w754179).w998765 E2)).congr fun K _ => ?_
  have := congrArg v083616 (c1 K)
  rw [w728465, w728465] at this
  exact w468927 this
theorem w305407 (l1 : v804937) (w079641 : v972529) (w285968 : w129794) (w485162 : w814132) (w599009 : w997614) (g1 : w496287) (w002667 : w645496.w914779) (w391106 : w573373) (m1 : w819929)
    (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) (hF : w811979) (w747348 : w971503) (ga : w378522) (g2 : w493547)
    (w731638 : w445206) : w183430 := by
  intro g r
  have main : ∀ σ (T T' : w300491 (g + r)) u (𝔲 : Sub r), w219914 σ T T' u → (∀ S ∈ 𝔲, S.IsSymm) →
      w457948 (w240665 𝔲 T') T' ≤ w457948 (w240665 𝔲 T) T ∧ (w457948 (w240665 𝔲 T) T ≤ w457948 (w240665 𝔲 T') T' →
        w851932 (fun K => w871141 (u K)) (v537254 (w240665 𝔲 T)) (v537254 (w240665 𝔲 T'))) := fun σ T T' u 𝔲 m hu => by
    have mv : ∀ {α X}, v879467 α → X ∈ w982834 g r → w913766 α X ∈ w982834 g r ∧ w457948 (w240665 𝔲 (w913766 α X)) (w913766 α X) = w457948 (w240665 𝔲 X) X ∧
        (∀ A ∈ v537254 (w240665 𝔲 X), α * A * α⁻¹ ∈ v537254 (w240665 𝔲 (w913766 α X))) ∧
        ∀ A ∈ v537254 (w240665 𝔲 (w913766 α X)), α⁻¹ * A * α ∈ v537254 (w240665 𝔲 X) := fun {α X} p q => by
      obtain ⟨c0, -, c1, c2⟩ := w399601 g r α p
      have a := ((w258653 g r X q).2.2.2 α p).1
      have i := nonsing_inv_nonsing_inv α (SymplecticGroup.symplectic_det p.1)
      refine ⟨a, ((c2 _ _ (c1 𝔲 X q)).2.2 X q).2.2.2, fun A h => (c2 _ _ (c1 𝔲 X q)).2.1 A h
        (((w743280 g r).2.2 X q).2.2.2.2.2 𝔲 hu).1.2.1, fun A h => ?_⟩
      have := ((w399601 g r _ c0).2.2.2 _ (w240665 𝔲 X) fun Y => by
        rw [c1 𝔲 X q, i, ← mul_assoc, ← mul_assoc, (w537616 p).2, one_mul, mul_assoc, (w537616 p).2, mul_one]).2.1 A h
        (((w743280 g r).2.2 _ a).2.2.2.2.2 𝔲 hu).1.2.1
      rwa [i] at this
    obtain ⟨b, c, hc, w⟩ := (w605206 g r T m.src).1
    have pα := w160631 w066881 b hc
    obtain ⟨a1, a2, a3, -⟩ := mv pα m.src
    obtain ⟨M, hM, G⟩ := g1 g
    obtain ⟨τ', u₀, m₀, -⟩ := G M hM dvd_rfl σ _ a1.2
    obtain ⟨T₁, u₁, m₁, -⟩ := ga g r σ _ τ' u₀ a1 m₀ 1 one_pos
    obtain ⟨β, pβ, w265582, rfl⟩ := g2 g r σ _ _ _ _ _ _ pα m m₁
    obtain ⟨B, L₀, s, e⟩ := v022429 w285968 m1 w743280 w605206 a1 hu w
    obtain ⟨γ, B', w096850, t1, s', t2, w823203⟩ := w755921 l1 w079641 w285968 w485162 w002667 w391106 m1 w066881 w894543 hF w747348 m₁ s
    obtain ⟨-, c2, -, w905775⟩ := mv pβ m.tgt
    obtain ⟨d1, d2, -, w485701⟩ := mv w096850 m₁.tgt
    obtain ⟨f1, f2⟩ := w557184 w285968 m1 w743280 w605206 d1 s'
    have w207706 := (w557184 w285968 m1 w743280 w605206 a1 s).2
    have w816711 := (congrArg sd t1).trans (w391106 g σ _ _ _ m₁.pure).1
    have w337210 : w457948 (w240665 𝔲 _) (w913766 γ (w913766 β T')) ≤ w457948 _ _ := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono f1))
    rw [← e] at w207706 w823203
    refine ⟨by omega, fun h => ?_⟩
    rw [← t1, ← v034729 w079641 w285968 w599009 m1 w066881 w894543 w743280 w399601 w605206 d1 hu s' (by omega)] at w823203
    exact w253933 (w537616 pα).1 (w537616 pβ).1 (w292373 w265582) (w253933 (α := 1) (α' := 1) (one_mul 1) (w537616 w096850).1
      (fun N _ => ⟨1, one_pos, fun K _ _ => ⟨0, by simp [w501138, w646542]⟩⟩) w823203 (fun A h => by simpa using h) w485701) a3 w905775
  intro σ T T' u 𝔲 m hu
  obtain ⟨w, m', hw⟩ := ((w731638 g r).1 σ T T' u m).1
  have a := (main _ _ _ _ 𝔲 m' hu).1
  exact ⟨le_antisymm (main _ _ _ _ 𝔲 m hu).1 a, w150641 m.w555095 hw ((main _ _ _ _ 𝔲 m hu).2 a)⟩

end w228282.G
