import Mathlib
import P.M94773
import P.M19542
import P.M63649
import P.M14486
import P.M50828
import P.M11101
import P.M31547
import P.M87296
import P.M06889
import P.M81826
import P.M61341

set_option autoImplicit false
namespace w810138
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma w510758 (M : v460876 g ℤ) : toR (v886128 M) = w163463 M := by
  ext i j; simp [toR, v886128, w163463]

private lemma w798397 (A B : v460876 g ℤ) : w163463 (A * B) = w163463 A * w163463 B := by
  ext i j; simp [w163463, Matrix.mul_apply]

private lemma w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := by
  ext i j; simp [v886128, Matrix.mul_apply]

private lemma w229953 (A B : v460876 g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma w397276 : w163463 (1 : v460876 g ℤ) = 1 := by
  ext i j; simp [w163463, Matrix.one_apply]

private lemma w545080 : v886128 (1 : v460876 g ℤ) = 1 := by
  ext i j; simp [v886128, Matrix.one_apply]

private lemma w487617 (A : v460876 g ℤ) : w163463 Aᵀ = (w163463 A)ᵀ := by
  ext i j; simp [w163463]

private lemma w406091 : w163463 (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [w163463, Matrix.J, Matrix.one_apply]

private lemma w842521 (γ : w467740 g) : γ.1 * (γ⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel γ)

private lemma w069599 (γ : w467740 g) : (γ⁻¹).1 * γ.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel γ)

private lemma w034915 (q : v460876 g ℚ) : ∃ (d : ℕ) (z : v460876 g ℤ), 0 < d ∧ v886128 z = (d : ℚ) • q := by
  classical
  let d : ℕ := ∏ p, ∏ r, (q p r).den
  have hd : 0 < d := Finset.prod_pos fun p _ => Finset.prod_pos fun r _ => (q p r).den_pos
  refine ⟨d, Matrix.of fun p r => ((d / (q p r).den : ℕ) : ℤ) * (q p r).num, hd, ?_⟩
  ext p r
  have hdvd : (q p r).den ∣ d := dvd_trans (Finset.dvd_prod_of_mem (fun r => (q p r).den) (Finset.mem_univ r))
    (Finset.dvd_prod_of_mem (fun p => ∏ r, (q p r).den) (Finset.mem_univ p))
  have hden : ((q p r).den : ℚ) ≠ 0 := by exact_mod_cast (q p r).den_ne_zero
  have hk : ((d / (q p r).den : ℕ) : ℚ) = (d : ℚ) / (q p r).den := Nat.cast_div hdvd hden
  simp only [v886128, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, hk]
  rw [← Rat.mul_den_eq_num]
  field_simp

private lemma w622185 (𝔷 : Lie g) : ∃ F₀ : Finset (v460876 g ℤ), (∀ z ∈ F₀, w163463 z ∈ w398963 𝔷) ∧
    w398963 𝔷 ≤ Submodule.span ℝ (w163463 '' (F₀ : Set (v460876 g ℤ))) := by
  classical
  let S : Set (v460876 g ℤ) := {z | v886128 z ∈ 𝔷}
  have hle : w398963 𝔷 ≤ Submodule.span ℝ (w163463 '' S) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨d, z, hd, hz⟩ := w034915 q
    have w055033 : z ∈ S := by
      show v886128 z ∈ 𝔷
      rw [hz]; exact 𝔷.smul_mem _ hq
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have : w163463 z = (d : ℝ) • toR q := by
      rw [← w510758, hz]; ext i j; simp [toR]
    have h2 : toR q = (d : ℝ)⁻¹ • w163463 z := by rw [this, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    show toR q ∈ _
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, w055033, rfl⟩)
  have hfg : (Submodule.span ℝ (w163463 '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨s', w863487, w537259⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨F₀, w049517, w899433⟩ := Finset.subset_set_image_iff.1 w863487
  refine ⟨F₀, fun z hz => ?_, ?_⟩
  · rw [← w510758]; exact Submodule.subset_span ⟨v886128 z, w049517 hz, rfl⟩
  · rw [← Finset.coe_image, w899433, ← w537259]; exact hle


private lemma w600617 (γ : w467740 g) :
    J (Fin g) ℝ * w163463 γ.1 = (w163463 (γ⁻¹).1)ᵀ * J (Fin g) ℝ := by
  have hT : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := by
    exact SymplecticGroup.mem_iff'.1 γ.2
  have hR : (w163463 γ.1)ᵀ * J (Fin g) ℝ * w163463 γ.1 = J (Fin g) ℝ := by
    have := congrArg w163463 hT
    simpa only [w798397, w487617, w406091] using this
  have hGH : w163463 γ.1 * w163463 (γ⁻¹).1 = 1 := by rw [← w798397, w842521, w397276]
  calc J (Fin g) ℝ * w163463 γ.1 = (w163463 γ.1 * w163463 (γ⁻¹).1)ᵀ * J (Fin g) ℝ * w163463 γ.1 := by
        rw [hGH, transpose_one, Matrix.one_mul]
    _ = (w163463 (γ⁻¹).1)ᵀ * ((w163463 γ.1)ᵀ * J (Fin g) ℝ * w163463 γ.1) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR]

private lemma w202919 (γ : w467740 g) (τ : w300491 g) (hτ : τ ∈ w499241 g) :
    w040329 (v089970 γ.1 τ) = w163463 γ.1 * w040329 τ * w163463 (γ⁻¹).1 ∧
      w814766 (v089970 γ.1 τ) = (w163463 (γ⁻¹).1)ᵀ * w814766 τ * w163463 (γ⁻¹).1 := by
  obtain ⟨hact, w217862, -, hQ⟩ := w465531 g
  have hα := (w217862 γ).1
  have hcx : w040329 (v089970 γ.1 τ) = w163463 γ.1 * w040329 τ * w163463 (γ⁻¹).1 := by
    rw [hact, ((hQ _ hα).2 τ hτ).2.1, w510758,
      Matrix.inv_eq_right_inv (by rw [← w798397, w842521, w397276])]
  refine ⟨hcx, ?_⟩
  rw [w814766, w814766, hcx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w600617]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

private lemma v459694 (G H Q Z : v460876 g ℝ) (hHG : H * G = 1) :
    ((G * Z * H)ᵀ * (Hᵀ * Q * H) * (G * Z * H) * (G * Q⁻¹ * Gᵀ)).trace =
      (Z * (Q⁻¹ * Zᵀ * Q)).trace := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : v460876 g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have w121703 : ∀ X : v460876 g ℝ, H * (G * X) = X := fun X => by rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT', w121703]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]
  rw [show Zᵀ * (Q * (Z * Q⁻¹)) = (Zᵀ * Q) * (Z * Q⁻¹) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma w131337 (G H Q Z : v460876 g ℝ) (hHG : H * G = 1) :
    G * Q⁻¹ * Gᵀ * (G * Z * H)ᵀ * (Hᵀ * Q * H) = G * (Q⁻¹ * Zᵀ * Q) * H := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : v460876 g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT']

theorem w690154 : w194522 := by
  intro g c 𝔩 τ₀ hc hN
  classical
  have w242663 : τ₀ ∈ w499241 g := hN.1
  obtain ⟨-, -, ⟨N, w115381⟩, -, ⟨A₀, hA₀, hcomm⟩, -⟩ := w085930 g 𝔩 τ₀ hN
  obtain ⟨-, -, -, w360717, -⟩ := w890549 g
  obtain ⟨𝔷, -, w027236⟩ := w360717 (𝔩 : Set (v460876 g ℚ))
  obtain ⟨F₀, w770265, w660210⟩ := w622185 𝔷
  have w307828 : ∀ B ∈ 𝔩, toR B ∈ w398963 𝔩 := fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩
  have w951016 : ∀ Y : v460876 g ℝ, (∀ B ∈ 𝔩, Y * toR B = toR B * Y) →
      ∃ b : (↑(F₀ : Set (v460876 g ℤ))) → ℝ, ∑ i, b i • w163463 i.1 = Y := fun Y hY =>
    (Fintype.mem_span_image_iff_exists_fun ℝ).1 (w660210 ((w027236 Y).2 hY))
  have w875130 : ∀ z ∈ F₀, ∀ B ∈ 𝔩, w163463 z * toR B = toR B * w163463 z := fun z hz =>
    (w027236 _).1 (w770265 z hz)
  obtain ⟨a, ha⟩ := w951016 (w040329 τ₀ - A₀) fun B hB => (hcomm _ (w307828 B hB)).1
  let adj : v460876 g ℤ → v460876 g ℝ := fun z => (w814766 τ₀)⁻¹ * (w163463 z)ᵀ * w814766 τ₀
  let ν : ℝ := 1 + ∑ z ∈ F₀, |(w163463 z * adj z).trace|
  have hν : 0 < ν := by positivity
  have w517532 : ∀ z ∈ F₀, (w163463 z * adj z).trace ≤ ν := fun z hz =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |(w163463 z * adj z).trace|)
      (fun _ _ => abs_nonneg _) hz).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨c', hc', w224482⟩ := w314442 g c hc
  obtain ⟨C, hC⟩ := w081541 (w613553 g) c' hc'
  let K : ℤ := ⌈C * ν⌉
  let E : Set ((↑(F₀ : Set (v460876 g ℤ))) → v460876 g ℤ) :=
    Set.pi Set.univ fun _ => {M | ∀ p q, M p q ∈ Set.Icc (-K) K}
  have hE : E.Finite := by
    refine Set.Finite.pi fun _ => ?_
    exact (Set.Finite.pi (t := fun _ : w613553 g => Set.pi Set.univ fun _ : w613553 g => Set.Icc (-K) K)
      fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset fun M hM p _ q _ => hM p q
  let w696482 : ((↑(F₀ : Set (v460876 g ℤ))) → v460876 g ℤ) → v460876 g ℝ := fun e => ∑ i, a i • w163463 (e i)
  let w101007 : Lie g × v460876 g ℝ → Set (w300491 g) := fun p => {σ ∈ w499241 g | w040329 σ - p.2 ∈ w398963 p.1}
  refine (((w235659 g c N hc).prod (hE.image w696482)).image w101007).subset ?_
  rintro _ ⟨⟨γ, rfl⟩, _, ⟨τ, w886642, rfl⟩, hσ⟩
  have hτ : τ ∈ w499241 g := w886642.1
  obtain ⟨hact, w217862, -, -⟩ := w465531 g
  have hα : v886128 γ.1 ∈ symplecticGroup (Fin g) ℚ := (w217862 γ).1
  have hGH : w163463 γ.1 * w163463 (γ⁻¹).1 = 1 := by rw [← w798397, w842521, w397276]
  have hHG : w163463 (γ⁻¹).1 * w163463 γ.1 = 1 := by rw [← w798397, w069599, w397276]
  have w594691 : (v886128 γ.1)⁻¹ = v886128 (γ⁻¹).1 :=
    Matrix.inv_eq_right_inv (by rw [← w231131, w842521, w545080])
  obtain ⟨w736717, -, w859965⟩ := w802910 g (v886128 γ.1) hα
  obtain ⟨w431854, w303194⟩ := w736717 𝔩
  obtain ⟨-, w559680, w810128⟩ := w859965 𝔩 w431854 w303194
  have hconj : ∀ Y ∈ w398963 𝔩, w163463 γ.1 * Y * w163463 (γ⁻¹).1 ∈ w398963 w431854 := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨B, hB, rfl⟩
      have h1 : v886128 γ.1 * B * (v886128 γ.1)⁻¹ ∈ w431854 := (w303194 B).1 hB
      have h2 : toR (v886128 γ.1 * B * (v886128 γ.1)⁻¹) = w163463 γ.1 * toR B * w163463 (γ⁻¹).1 := by
        rw [w229953, w229953, w594691, w510758, w510758]
      show w163463 γ.1 * toR B * w163463 (γ⁻¹).1 ∈ w398963 w431854
      rw [← h2]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, Matrix.add_mul]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ r hx
  have w841930 : w496948 𝔩 τ := ((w504161 g 𝔩 τ₀ hN).2.1 τ w886642).1
  obtain ⟨-, w843210⟩ := w202919 γ τ hτ
  have w557112 : (w814766 τ).det = 1 := ((w550940 g).1 τ hτ).2.2.2.1
  have w578721 : (w814766 τ)⁻¹ * w814766 τ = 1 := Matrix.nonsing_inv_mul _ (by rw [w557112]; exact isUnit_one)
  have w165464 : (w814766 (v089970 γ.1 τ))⁻¹ = w163463 γ.1 * (w814766 τ)⁻¹ * (w163463 γ.1)ᵀ := by
    rw [w843210]
    refine Matrix.inv_eq_left_inv ?_
    have hT : (w163463 γ.1)ᵀ * (w163463 (γ⁻¹).1)ᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (w163463 γ.1)ᵀ, hT, Matrix.one_mul, ← Matrix.mul_assoc (w814766 τ)⁻¹, w578721,
      Matrix.one_mul, hGH]
  have w496678 : ∀ i : (↑(F₀ : Set (v460876 g ℤ))),
      (∀ B ∈ 𝔩, adj i.1 * toR B = toR B * adj i.1) ∧ (w814766 τ)⁻¹ * (w163463 i.1)ᵀ * w814766 τ = adj i.1 :=
    fun i => by
      obtain ⟨h1, h2⟩ := w223266 g 𝔩 τ₀ (w163463 i.1) hN (w875130 i.1 i.2)
      exact ⟨h1, h2 τ w886642⟩
  let 𝒜 : Set (v460876 g ℤ) := Set.range fun i : (↑(F₀ : Set (v460876 g ℤ))) => γ.1 * i.1 * (γ⁻¹).1
  have w497828 : ∀ z : v460876 g ℤ, w163463 (γ.1 * z * (γ⁻¹).1) = w163463 γ.1 * w163463 z * w163463 (γ⁻¹).1 :=
    fun z => by rw [w798397, w798397]
  have w592256 : ∀ A ∈ 𝒜, ((w163463 A)ᵀ * w814766 (v089970 γ.1 τ) * w163463 A * (w814766 (v089970 γ.1 τ))⁻¹).trace ≤ ν := by
    rintro _ ⟨i, rfl⟩
    rw [w165464, w843210, w497828, v459694 _ _ _ _ hHG, (w496678 i).2]
    exact w517532 i.1 i.2
  have hadj : ∀ A ∈ 𝒜, (w814766 (v089970 γ.1 τ))⁻¹ * (w163463 A)ᵀ * w814766 (v089970 γ.1 τ) ∈
      Submodule.span ℝ (w163463 '' 𝒜) := by
    rintro _ ⟨i, rfl⟩
    rw [w165464, w843210, w497828, w131337 _ _ _ _ hHG, (w496678 i).2]
    obtain ⟨b, hb⟩ := w951016 (adj i.1) (w496678 i).1
    rw [← hb, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← w497828]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨(w431854, w696482 fun i => γ.1 * i.1 * (γ⁻¹).1), ⟨⟨w559680 γ rfl N w115381, v089970 γ.1 τ, hσ, ?_⟩,
    _, ?_, rfl⟩, ?_⟩
  · rw [hact]; exact (w810128 τ hτ).1 w841930
  · intro i _ p q
    have w700477 := hC (w814766 (v089970 γ.1 τ)) _ ν 𝒜 (w224482 _ hσ).1 hν w592256 _ ⟨i, rfl⟩ (hadj _ ⟨i, rfl⟩) p q
    have h := abs_le.1 (w700477.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have hW : w696482 (fun i => γ.1 * i.1 * (γ⁻¹).1) = w163463 γ.1 * (w040329 τ₀ - A₀) * w163463 (γ⁻¹).1 := by
      simp only [w696482, ← ha, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, w497828]
    have w102701 : v089970 γ.1 '' v460018 𝔩 τ₀ = v460018 w431854 (w913766 (v886128 γ.1) τ₀) := by
      rw [← (w810128 τ₀ w242663).2.2.2.1]
      exact Set.image_congr fun x _ => hact _ _
    obtain ⟨w515088, -⟩ := w202919 γ τ₀ w242663
    have w132686 : w040329 (w913766 (v886128 γ.1) τ₀) = w163463 γ.1 * w040329 τ₀ * w163463 (γ⁻¹).1 := by
      rw [← hact]; exact w515088
    have hA' := hconj A₀ hA₀
    rw [w102701]
    ext σ'
    simp only [w101007, v460018, Set.mem_ofPred_eq, hW, w132686]
    have hsplit : w040329 σ' - w163463 γ.1 * (w040329 τ₀ - A₀) * w163463 (γ⁻¹).1 =
        (w040329 σ' - w163463 γ.1 * w040329 τ₀ * w163463 (γ⁻¹).1) + w163463 γ.1 * A₀ * w163463 (γ⁻¹).1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa using (w398963 w431854).sub_mem h2 hA'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (w398963 w431854).add_mem h2 hA'⟩

end w810138
