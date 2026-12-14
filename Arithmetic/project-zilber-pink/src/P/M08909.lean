import P.M27066

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w399838.w424436.w116567
open w581521 w581521.L Matrix Finset w399838.w060607
open w581521.Top.U hiding w943200
open w581521.W (w039537)
variable {F G : Sc} {R n m k : ℕ}
theorem w029846 (x : w295602 n ℚ) : ∃ (d : ℚ) (z : w295602 n ℤ), d ≠ 0 ∧ w684624 z = d • x := by
  obtain ⟨⟨d, p⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z e using h
  exact ⟨d, z, Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero p), funext fun i => (e i).trans (zsmul_eq_mul _ _)⟩
theorem v930430 (φ : Matrix (Fin n) (Fin m) ℤ) (z : w295602 m ℤ) : w684624 (φ *ᵥ z) = φ.map (Int.cast : ℤ → ℚ) *ᵥ w684624 z :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec φ z i
theorem w737859 (L : w148367 n) (x : w295602 n ℤ) : ad L ℚ (w684624 x) = (ad L ℤ x).map (Int.cast : ℤ → ℚ) :=
  Matrix.ext fun _ _ => by
    simp only [ad, w684624, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem inj {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] {φ : Matrix (Fin n) (Fin m) S} (h : φ.rank = m) :
    LinearMap.ker φ.mulVecLin = ⊥ := by
  have := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← rank, h, Module.finrank_fin_fun] at this
  exact Submodule.finrank_eq_zero.1 (by omega)
theorem w620623 {φ : Matrix (Fin n) (Fin m) ℚ} (h : LinearMap.ker φ.mulVecLin = ⊥) : ∃ ψ : Matrix (Fin m) (Fin n) ℚ, ψ * φ = 1 :=
  (φ.mulVecLin.exists_leftInverse_of_injective h).elim fun ψ e => ⟨LinearMap.toMatrix' ψ, ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e _⟩
theorem v236714 {φ : Matrix (Fin n) (Fin m) ℚ} {χ : Matrix (Fin n) (Fin k) ℚ} {ψ : Matrix (Fin m) (Fin n) ℚ} (e : ψ * φ = 1)
    (h : ∀ i, ∃ y, φ *ᵥ y = χ *ᵥ Pi.single i 1) :
    φ * (ψ * χ) = χ := ext_of_mulVec_single fun i => (h i).elim fun y q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← q, mulVec_mulVec y, e, one_mulVec]
theorem w779582 (l : w013658 F) (h : w961495 F G) (w833695 : w744042 F) : w287672 G := by
  intro D H R φ y s w476353 w168457 w592866 w419095 e
  have g := h.1
  have b := s.1
  obtain ⟨m, χ, w650656, w567119, hχ⟩ := ((w833695 D R _ ⊥ s).2.2.2 w592866).2.2.2.2.2
  obtain ⟨ψ, a⟩ := w620623 (inj w476353)
  obtain ⟨ω, a'⟩ : ∃ ω : Matrix (Fin m) (Fin D.n) ℚ, ω * χ.map (Int.cast : ℤ → ℚ) = 1 := w620623 (LinearMap.ker_eq_bot'.2 fun x q => by
    obtain ⟨d, z, d0, p⟩ := w029846 x
    obtain rfl := LinearMap.ker_eq_bot'.1 (inj w650656) z (funext fun i => Int.cast_eq_zero.1 (congrFun
      ((v930430 χ z).trans (show _ = (0 : w295602 _ ℚ) by rw [p, mulVec_smul]; exact smul_eq_zero_of_right d q)) i))
    exact (smul_eq_zero_iff_right d0).1 (p.symm.trans (funext fun _ => Int.cast_zero)))
  have c1 : ∀ i, w684624 (Pi.single i 1 : w295602 m ℤ) = Pi.single i 1 := fun i => funext fun j => by simp [w684624, Pi.single_apply]
  have f1 : φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = χ.map (Int.cast : ℤ → ℚ) := v236714 a fun i => by rw [← c1, ← v930430]; exact (hχ _).2 ⟨_, rfl⟩
  have f2 : χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = φ := v236714 a' fun i => by
    obtain ⟨d, z, d0, p⟩ := w029846 (φ *ᵥ Pi.single i 1)
    obtain ⟨w, rfl⟩ := (hχ z).1 ⟨d • Pi.single i 1, (mulVec_smul _ _ _).trans p.symm⟩
    exact ⟨d⁻¹ • w684624 w, by rw [mulVec_smul, ← v930430, p, inv_smul_smul₀ d0]⟩
  have a1 : ψ * χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = 1 := by rw [Matrix.mul_assoc, f2, a]
  have a2 : ω * φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = 1 := by rw [Matrix.mul_assoc, f1, a']
  generalize ψ * χ.map (Int.cast : ℤ → ℚ) = β at f1 a1 a2
  have w : ∀ i, φ *ᵥ β *ᵥ Pi.single i 1 = w684624 (χ *ᵥ Pi.single i 1) := fun i => by rw [mulVec_mulVec, f1, v930430, c1]
  have w476996 : ∀ i k j, ∃ z : ℤ, (z : ℚ) = ((ω * φ) *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := fun i k j => by
    have q : φ *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1 = w684624 (ad D.L ℤ (χ *ᵥ Pi.single i 1) *ᵥ χ *ᵥ Pi.single j 1) := by
      rw [w949582.w059037 w168457, w, w, v930430 (ad _ _ _), w737859]
    obtain ⟨z, u⟩ := (hχ _).1 ⟨_, q⟩
    exact ⟨z k, by rw [← mulVec_mulVec, q, u, v930430, mulVec_mulVec, a', one_mulVec]; rfl⟩
  obtain ⟨L, p, w674330, w399631, w253539, -, -⟩ := w683317 H a1 a2 w476996
  have w566685 : m ≤ R := (v857391 a').2.trans s.2.1
  have lq : w949582 L D.L (φ * β) := w949582.mul (L' := H.L) w674330.2.2.1 w168457
  have lc : w949582 L D.L (w246276 ℂ (φ * β)) := lq.v508012 ℂ
  have sc : w943200 (F R) (w246276 ℂ (φ * β)) := by rw [f1]; exact (w567119.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ)
  have nR : Fintype.card (Fin D.n) ≤ F^[2] R := v325187 (s.2.1.trans (up g R 0 2))
  have u : ∀ w w', w734571 (F R) w' → w246276 ℂ (φ * β) * ad L ℂ w = ad D.L ℂ w' * w246276 ℂ (φ * β) → w943200 (F^[4] R) (ad L ℂ w) := fun w w' o q i j =>
    w145165 (F := F) l (w244288 g b 3) (w566685.trans (up g R 0 3)) (x := (ad L ℂ w · j)) (Function.LeftInverse.injective (g := (w246276 ℂ ω).mulVec) fun z => by
      rw [mulVec_mulVec, ← w675402, f1, a', w568596, one_mulVec]) (sc.mono (up g R 1 3)) (fun t => (congrArg (w123946 _) (congrFun (congrFun q t) j)).mpr
        (w047662 (F := F) g (w244288 g b 2) nR (w747043 (F := F) g (s.mono (w389279 g R)) o) (sc.mono (up g R 1 2)) t j)) i
  have sl : w812906 (F^[4] R) L := ⟨w244288 g b _, w566685.trans (up g R 0 4), fun i k j => w309205 (w661304 (Int.castRingHom ℂ) Int.cast_injective (by
    simpa [ad, Pi.single_apply] using u (Pi.single i 1) _ (by rw [mulVec_single_one]; exact fun t => sc t i) (lc _) k j))⟩
  have r : w246276 ℝ (φ * β) * ad L ℝ (w343542 (ω * φ) *ᵥ H.y₀) = ad D.L ℝ y * w246276 ℝ (φ * β) := by
    rw [w550753, Matrix.sub_mul, sub_eq_zero] at e
    rw [lq.v508012 ℝ, w675402, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (· * w246276 ℝ β) ((congrArg (fun v => ad D.L ℝ (w246276 ℝ φ *ᵥ v) * w246276 ℝ φ) w253539).trans e.symm)
  have r' : w246276 ℂ (φ * β) * ad L ℂ (v337716 (w343542 (ω * φ) *ᵥ H.y₀)) = ad D.L ℂ (v337716 y) * w246276 ℂ (φ * β) := by
    rw [w108612, w108612, show w246276 ℂ (φ * β) = (w246276 ℝ (φ * β)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [w246276]]
    exact Matrix.map_mul.symm.trans ((congrArg (fun M => M.map Complex.ofRealHom) r).trans Matrix.map_mul)
  have w081994 : w734571 (G R) (v337716 (w343542 (ω * φ) *ᵥ H.y₀)) := (w007336 l sl p (u _ _ (w734571.mono (w389279 g R) fun t => w174985 Complex.ofRealHom (w419095 t)) r')).mono
    (h.v858917 R 5)
  have sd : w224615 ⟨m, L, _, p⟩ (G R) := w428210.2 ⟨sl.mono (h.v858917 R 4), fun i => w661304 Complex.ofRealHom Complex.ofReal_injective (w081994 i)⟩
  exact ⟨⟨m, L, _, p⟩, β, ω * φ, χ, w674330, w399631, a1, a2, w253539, sd, w567119.mono (h.v858917 R 1), f1.symm, hχ⟩
theorem w572362 (h : w961495 F G) : w252558 G := by
  intro R m H b hm s
  have g := h.1
  obtain ⟨D, ι, π, d⟩ := w611927 H
  let e := (finSigmaFinEquiv (n := fun j => (H j).n)).symm
  obtain ⟨β, β', e1, e2⟩ : ∃ (β : Matrix _ _ ℚ) (β' : Matrix _ _ ℚ), (∀ x a, β x a = ι (e a).1 x (e a).2) ∧ ∀ a x, β' a x = π (e a).1 (e a).2 x :=
    ⟨of _, of _, fun _ _ => rfl, fun _ _ => rfl⟩
  have o : ∀ i j k l, (π i * ι j) k l = if (⟨i, k⟩ : Σ j, Fin (H j).n) = ⟨j, l⟩ then 1 else 0 := fun i j k l => by
    obtain rfl | q := eq_or_ne j i
    · simp [(d.w942729 j).one, one_apply]
    · rw [d.w358304 i j q, if_neg fun u => q (congrArg Sigma.fst u).symm]; rfl
  have a : β * β' = 1 := d.sum ▸ Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, Matrix.sum_apply]
    exact (e.sum_comp fun p => ι p.1 x p.2 * π p.1 p.2 y).trans (Fintype.sum_sigma _)
  have a' : β' * β = 1 := Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, one_apply, ← e.injective.eq_iff]; exact o _ _ _ _
  have z : ∀ P : ℚ → Prop, P 0 → P 1 → ∀ j x k, P ((β' * ι j) x k) ∧ P ((π j * β) k x) := fun P p q j x k => by
    simp only [mul_apply, e1, e2]
    constructor <;> rw [← mul_apply, o] <;> split_ifs <;> assumption
  have c : ∀ i k j, (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k =
      (β' * ι (e i).1 * ((H (e i).1).L.c (e i).2).map (Int.cast : ℤ → ℚ) * (π (e i).1 * β) : Matrix _ _ ℚ) k j := fun i k j => by
    rw [show β *ᵥ Pi.single i 1 = ι (e i).1 *ᵥ Pi.single (e i).2 1 from funext fun x => by simp [e1], (d.w942729 _).inc,
      show ad (H (e i).1).L ℚ (Pi.single (e i).2 1) = ((H (e i).1).L.c (e i).2).map Int.cast by simp [ad, Pi.single_apply],
      mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
    simp only [Matrix.mul_assoc]; rfl
  have w174531 := z (· ∈ (Int.castRingHom ℚ).range) (zero_mem _) (one_mem _)
  have w846178 := z (w123946 R) (w031921 (w583709 b)) (w428646 b)
  obtain ⟨L, p, -, -, y, t, hc⟩ := w683317 D a a' fun i k j => by
    rw [c, mul_apply]
    refine (Int.castRingHom ℚ).mem_range.1 (sum_mem fun u _ => mul_mem ?_ (w174531 _ _ _).2)
    rw [mul_apply]
    exact sum_mem fun v _ => mul_mem (w174531 _ _ _).1 ((Int.castRingHom ℚ).mem_range_self _)
  refine ⟨⟨_, L, _, p⟩, fun j => β' * ι j, fun j => π j * β, ⟨fun j => ⟨?_, fun x => ?_, t.w314679.mul (d.w942729 j).w314679⟩, ?_, fun i j q => ?_,
    fun j => ?_⟩, w959608 (h.v858917 R 2) (w428210.2 ⟨⟨w244288 g b _, ?_, fun i k j => w277309 ((hc i k j).trans (c i k j)) ?_⟩, fun i => ?_⟩),
    fun j => ⟨fun x k => w758391 (w846178 j x k).1 (h.v858917 R 0), fun k x => w758391 (w846178 j x k).2 (h.v858917 R 0)⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, (d.w942729 j).one]
  · simp only [← mulVec_mulVec, t.inc, (d.w942729 j).inc, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, d.sum, Matrix.one_mul, Matrix.mul_one, a']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, d.w358304 i j q]
  · exact (congrArg (· *ᵥ _) (w675402 (R := ℝ) _ _)).trans ((mulVec_mulVec _ _ _).symm.trans ((congrArg _ y).trans (d.w253539 j)))
  · exact (Finset.sum_le_card_nsmul _ _ R fun j _ => (s j).2.1.1).trans ((v904578 (v325187 hm) le_rfl).trans ((w578259 g b (k := 1)).trans (up g R 1 2)))
  · exact w047662 (F := F) g (w774495 g b) (v325187 ((s _).2.1.1.trans (w389279 g R))) (w047662 g b (v325187 (s _).2.1.1) (fun x k => (w846178 _ x k).1)
      fun u v => w511838 ((s _).2.1.2 _ u v) (w583709 b)) (fun k x => w758391 (w846178 _ x k).2 (w389279 g R)) k j
  · have : (w343542 β' *ᵥ D.y₀) i = (H (e i).1).y₀ (e i).2 := by
      rw [← d.w253539 (e i).1]; simp only [mulVec, dotProduct, w343542, map_apply, e2]
    exact (congrArg (w123946 _) this).mpr (w758391 ((w428210.1 (s _)).2 _) (up g R 0 2))
end w399838.w424436.w116567
