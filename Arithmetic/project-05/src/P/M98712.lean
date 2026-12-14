module
public import P.M62515
public import P.M31915
public import P.M35996
public import P.M16151
public import P.M71365
public import P.M43385
import P.M19194
import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655 w459132

private theorem w623780 {G : ℕ → ℕ} (hG : w767388 G) {g r n m : ℕ} (hr : r + 1 ≤ m)
    (hg : g ≤ m) (hn : n ≤ r) : ((r + 2) * 2 ^ (g + 1)) ^ n ≤ G^[2] m ∧ g * n ≤ G^[2] m := by
  have h1 : (r + 2) * 2 ^ (g + 1) ≤ G^[1] m := by
    calc (r + 2) * 2 ^ (g + 1) ≤ (m + 2) * (m + 2) ^ (m + 1) :=
          Nat.mul_le_mul (by omega)
            ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (m + 2) ^ (m + 2) := by ring
      _ ≤ G^[1] m := hG.2 m
  have h2 : n ≤ G^[1] m := (by omega : n ≤ m).trans (hG.w016201 1 m)
  exact ⟨hG.v049081 h1 h2, hG.v904578 (hg.trans (hG.w016201 1 m)) h2⟩

section w870827
variable {r : ℕ} {B : Finset (Fin (r + 1))} {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k]
  {θ : k} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

open Classical in
private theorem w870827.w887264 (hG : w767388 G) (w947525 : v074912.v602443 G)
    (w473844 : w870827 G θ ρ μ qs e z o B m₀) (hrm : r + 1 ≤ w473844.m) :
    Field.w133511 (G^[11] w473844.m) (fun t : w473844.T => w473844.w t)
      ((Finset.univ.image fun p : Fin w473844.Z.n × w421540 r B => w473844.Z.D p.1 (w473844.w p.2)) ∪
        Finset.univ.image fun b' : B => (w473844.w (w421540.v589447 b'))⁻¹) := by
  classical
  let E : w198150 := { K := w473844.Z.K, τ := w473844.T, y := fun t => w473844.w t, indep := w473844.indep }
  have w240261 : ∀ i, w854558 (G w473844.m) E.y (w473844.w i) := w473844.size
  have hn := w473844.w804391
  have w740289 : ∀ c : ℤ, c.natAbs ≤ 1 → w854558 (G^[2] w473844.m) E.y (c : w473844.Z.K) :=
    fun c hc => w947525.w496484.v456241 (w240261 w421540.v384309) c (hc.trans Nat.one_le_two_pow)
  have hcard : Fintype.card E.τ ≤ G^[2] w473844.m :=
    (w473844.w293364.trans (by omega)).trans (hG.w016201 2 w473844.m)
  have hD : ∀ j i, w854558 (G^[3] w473844.m) E.y (w473844.Z.D j (w473844.w i)) := by
    intro j i
    refine w947525.v187407 E (G^[2] w473844.m) (w473844.Z.D j) (w473844.w i) ⟨hcard, hcard, fun t => ?_⟩
      ((w240261 i).mono
        (show G^[1] w473844.m ≤ G^[2] w473844.m from hG.w324033 (by norm_num) le_rfl))
    have h := w473844.dual j (w473844.free.symm t)
    rw [Equiv.apply_symm_apply] at h
    change w854558 _ _ (w473844.Z.D j (w473844.w t.1))
    rw [h]
    split_ifs
    · exact_mod_cast w740289 1 (by simp)
    · exact_mod_cast w740289 0 (by simp)
  have hinv : ∀ b' : B, w854558 (G^[2] w473844.m) E.y (w473844.w (w421540.v589447 b'))⁻¹ := fun b' =>
    w947525.w496484.v308409 (w240261 (w421540.v589447 b'))
  refine ⟨?_, fun x hx => ?_⟩
  · have hB : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
    calc _ ≤ _ := Finset.card_union_le _ _
      _ ≤ w473844.Z.n * Fintype.card (w421540 r B) + B.card := by
          gcongr
          · exact Finset.card_image_le.trans (by simp)
          · exact Finset.card_image_le.trans (by simp)
      _ ≤ w473844.m * (1 + (w473844.m + (w473844.m * w473844.m + (w473844.m * w473844.m + w473844.m)))) + w473844.m := by
          rw [w102465]
          gcongr <;> omega
      _ ≤ (w473844.m + 1) ^ 4 := by nlinarith [Nat.zero_le w473844.m]
      _ ≤ G^[3] w473844.m := hG.v049081 (by have := hG.w877084 2 w473844.m; omega)
          ((by norm_num : 4 ≤ 1000).trans (hG.w397981 w473844.m))
      _ ≤ G^[11] w473844.m := hG.w324033 (by norm_num) le_rfl
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨⟨j, i⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hD j i).mono (hG.w324033 (by norm_num) le_rfl)
  · obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hx
    exact (hinv b').mono (hG.w324033 (by norm_num) le_rfl)

open Classical in
private theorem w870827.w879583 (hG : w767388 G) {g : ℕ} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : w352902 ρ)
    (w645461 : ∀ a b l, ∃ Q, v992012 g Q ∧ w809924 θ Q = ω.c a b l) (hq : v992012 g qs)
    (hs : (w809924 θ qs).IsHomogeneous e) (w240261 : aeval z (w809924 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (w473844 : w870827 G θ ρ μ qs e z o B m₀) (hgm : g ≤ w473844.m)
    (hrm : r + 1 ≤ w473844.m) (hn : w473844.Z.n ≤ r) (φ : w439130.V.v294081 w473844.Z.K F) (w884877 : z o ≠ 0)
    (hD : ∀ j i, w473844.Z.D j (w473844.w i) ∈ φ.A) (hinv : ∀ b' : B, (w473844.w (w421540.v589447 b'))⁻¹ ∈ φ.A)
    (hw : ∀ i, w473844.w i ∈ φ.A ∧ φ.val (w473844.w i) = w034303 θ qs e z o i)
    (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) (hvb : ∀ b', v (z b') ≤ v (z b)) :
    ∃ I : Fin w473844.Z.n → w421540 r B, w105166 w473844.Z w473844.w φ I ≠ 0 ∧
      w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ v b ≤
        (if IsNonarchimedean v then 1 else (G^[2] w473844.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] w473844.m) * v (w105166 w473844.Z w473844.w φ I) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
          (I t = w421540.v687809 l b' ∨ I t = w421540.shift l b')) ∨
        ∃ b' : B, b'.1 = b ∧ I t = w421540.v589447 b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (w473844.w (I t))) = 1 ∨
        ∃ b' : B, I t = w421540.v589447 b' ∧ v (φ.val (w473844.w (I t))) ≤ 1) := by
  have hzb : z b ≠ 0 := fun h =>
    w884877 (v.eq_zero.mp (le_antisymm (by simpa [h] using hvb o) (v.nonneg _)))
  set b' : B := ⟨b, (hB b).2 hzb⟩ with hb'
  have w529691 : w473844.Z.ξ b ≠ 0 := w473844.w924029 b'
  have w349395 : ∀ l, φ.val (w473844.w (w421540.v687809 l b')) = z l / z b := fun l => by
    rw [(hw _).2]
    change (z l / z o) / (z b / z o) = z l / z b
    field_simp
  have w008990 : ∀ l, v (z l / z b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hvb l) (v.nonneg _)
  have w909368 : φ.val (w473844.w (w421540.v589447 b')) ≠ 0 := by
    have hσ := hs.v526583 (z o)⁻¹ z
    rw [show (fun i => (z o)⁻¹ * z i) = fun l => z l / z o from funext fun i => by ring] at hσ
    rw [(hw _).2]
    change aeval (fun l => z l / z o) (w809924 θ qs) / (z b / z o) ^ e ≠ 0
    rw [hσ]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero w884877)) w240261)
      (pow_ne_zero _ (div_ne_zero hzb w884877))
  let U : Option (Fin (r + 1)) → w421540 r B := fun κ => κ.elim (w421540.v589447 b') fun l =>
    if v (z l / z b) = 1 then w421540.v687809 l b' else w421540.shift l b'
  have hU : ∀ l, (φ.val (w473844.w (U (some l))) ≠ 0 ∧ v (φ.val (w473844.w (U (some l)))) ≤ 2 ∧
      (IsNonarchimedean v → v (φ.val (w473844.w (U (some l)))) = 1)) ∧
      ∀ j, w473844.Z.D j (w473844.w (U (some l))) = w473844.Z.D j (w473844.w (w421540.v687809 l b')) := by
    intro l
    by_cases h : v (z l / z b) = 1
    · simp only [U, Option.elim, h, ↓reduceIte, w349395]
      exact ⟨⟨fun h0 => by simp [h0] at h, by linarith, fun _ => trivial⟩, fun _ => trivial⟩
    · simp only [U, Option.elim, h, ↓reduceIte, w473844.w918033, map_add,
        Derivation.map_one_eq_zero, zero_add]
      have w800729 : φ.val (1 + w473844.w (w421540.v687809 l b')) = 1 + z l / z b := by
        have := (w921950 φ (fun _ : Unit => w473844.w (w421540.v687809 l b')) (fun _ => (hw _).1)
          (1 + X ())).2
        simpa [w349395] using this
      rw [w800729]
      refine ⟨⟨fun h0 => h ?_, ?_, fun w573381 => le_antisymm ?_ ?_⟩, fun _ => trivial⟩
      · rw [show z l / z b = -1 by linear_combination h0, map_neg_eq_map, map_one]
      · exact (v.add_le 1 _).trans (by rw [map_one]; linarith [w008990 l])
      · exact (w573381 1 _).trans (max_le (map_one v).le (w008990 l))
      · have h1 := w573381 (1 + z l / z b) (-(z l / z b))
        rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h1
        exact (le_max_iff.mp h1).resolve_right (not_le.mpr (lt_of_le_of_ne (w008990 l) h))
  let V : Option (Fin (r + 1)) → Fin w473844.Z.n → F := fun κ j =>
    φ.val (w473844.Z.D j (w473844.w (U κ))) / φ.val (w473844.w (U κ))
  have w411111 : ∀ L : Fin w473844.Z.n → Option (Fin (r + 1)),
      w105166 w473844.Z w473844.w φ (U ∘ L) = (Matrix.of fun i j => V (L i) j).det := fun L => by
    rw [w105166, ← Matrix.det_transpose]
    rfl
  have w221092 : ∀ l j, φ.val (w473844.Z.D j (w473844.w (w421540.v687809 l b'))) =
      φ.val (w473844.w (U (some l))) * V (some l) j := fun l j => by
    simp only [V]
    rw [(hU l).2 j]
    field_simp [(hU l).1.1]
  have w825956 : ∀ l, w473844.Z.ξ l ∈ φ.A := fun l => w473844.w341829 l ▸ (hw _).1
  have hex : ∃ L : Fin w473844.Z.n → Option (Fin (r + 1)), w105166 w473844.Z w473844.w φ (U ∘ L) ≠ 0 := by
    have hlt : ∀ t : Fin w473844.Z.n, ∃ l, w421540.v724479 l = ((w473844.free t : w473844.T) : w421540 r B) :=
      fun t => by
        obtain ⟨l, -, hl⟩ := Finset.mem_image.mp (w473844.w102315 (w473844.free t).2)
        exact ⟨l, hl⟩
    choose lt hlt using hlt
    have hK : ∀ l j, w473844.Z.D j (w473844.Z.ξ l) = w473844.Z.ξ b * w473844.Z.D j (w473844.w (w421540.v687809 l b')) -
        w473844.w (w421540.v687809 l b') * w473844.Z.ξ b ^ 2 * w473844.Z.D j (w473844.w (w421540.v687809 o b')) := by
      intro l j
      have h1 := congrArg (w473844.Z.D j) (w473844.w197162 l b')
      have h2 := congrArg (w473844.Z.D j) (w473844.w197162 o b')
      have h3 := w473844.w197162 o b'
      rw [w473844.w977249] at h2 h3
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1 h2
      rw [Derivation.map_one_eq_zero] at h2
      linear_combination (-1 : w473844.Z.K) * h1 + (w473844.w (w421540.v687809 l b') * w473844.Z.ξ b) * h2 -
        (w473844.w (w421540.v687809 l b') * w473844.Z.D j (w473844.Z.ξ b)) * h3
    let γ : Fin w473844.Z.n → Option (Fin (r + 1)) → F := fun t κ => κ.elim 0 fun l =>
      φ.val (w473844.w (U (some l))) * ((if l = lt t then φ.val (w473844.Z.ξ b) else 0) -
        if l = o then φ.val (w473844.w (w421540.v687809 (lt t) b')) * φ.val (w473844.Z.ξ b) ^ 2 else 0)
    have w908846 : (Matrix.of fun t j => ∑ κ, γ t κ * V κ j) = 1 := by
      ext t j
      rw [Matrix.one_apply, Matrix.of_apply, Fintype.sum_option]
      have w107972 := w921950 φ ![w473844.Z.ξ b, w473844.Z.D j (w473844.w (w421540.v687809 (lt t) b')),
        w473844.w (w421540.v687809 (lt t) b'), w473844.Z.D j (w473844.w (w421540.v687809 o b'))]
        (fun i => by fin_cases i <;> simp [w825956, hD, (hw _).1]) (X 0 * X 1 - X 2 * X 0 ^ 2 * X 3)
      simp only [map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at w107972
      have w559697 : w473844.Z.D j (w473844.Z.ξ (lt t)) = if j = t then 1 else 0 := by
        rw [← w473844.w341829, hlt t]
        exact w473844.dual j t
      rw [← hK, w559697] at w107972
      have hsum : ∑ l, γ t (some l) * V (some l) j = φ.val (w473844.Z.ξ b) *
          φ.val (w473844.Z.D j (w473844.w (w421540.v687809 (lt t) b'))) -
          φ.val (w473844.w (w421540.v687809 (lt t) b')) * φ.val (w473844.Z.ξ b) ^ 2 *
            φ.val (w473844.Z.D j (w473844.w (w421540.v687809 o b'))) := by
        have hl : ∀ l, γ t (some l) * V (some l) j =
            ((if l = lt t then φ.val (w473844.Z.ξ b) else 0) -
              if l = o then φ.val (w473844.w (w421540.v687809 (lt t) b')) * φ.val (w473844.Z.ξ b) ^ 2
              else 0) * φ.val (w473844.Z.D j (w473844.w (w421540.v687809 l b'))) := fun l => by
          simp only [γ, Option.elim]
          rw [w221092]
          ring
        simp only [hl, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum, ← w107972.2]
      simp only [γ, Option.elim, zero_mul, zero_add]
      by_cases h : t = j
      · simp [h, φ.v511997]
      · simp [h, Ne.symm h, φ.v767216]
    have w557112 := congrArg Matrix.det w908846
    rw [w776990, Matrix.det_one] at w557112
    obtain ⟨L, -, hL⟩ := Finset.exists_ne_zero_of_sum_ne_zero (w557112 ▸ one_ne_zero)
    exact ⟨L, (w411111 L).symm ▸ right_ne_zero_of_mul hL⟩
  obtain ⟨L₀, w706792⟩ := Finite.exists_max fun L : Fin w473844.Z.n → Option (Fin (r + 1)) =>
    v (w105166 w473844.Z w473844.w φ (U ∘ L))
  have hmax : ∀ L : Fin w473844.Z.n → Option (Fin (r + 1)),
      v (Matrix.of fun i j => V (L i) j).det ≤ v (w105166 w473844.Z w473844.w φ (U ∘ L₀)) :=
    fun L => w411111 L ▸ w706792 L
  have w713276 : w105166 w473844.Z w473844.w φ (U ∘ L₀) ≠ 0 := fun h0 => by
    obtain ⟨L, hL⟩ := hex
    have := w706792 L
    rw [h0, map_zero] at this
    exact hL (v.eq_zero.mp (le_antisymm this (v.nonneg _)))
  choose w993658 w652545 w894379 using w645461
  set N := max 1 (v (algebraMap k F θ)) with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  let w703996 : Option (Fin (r + 1)) → w421540 r B := fun o' =>
    o'.elim w421540.v384309 fun l => w421540.v687809 l b'
  let coef : Fin ω.g → Fin (r + 1) → w473844.Z.K := fun a l =>
    aeval (fun o' => w473844.w (w703996 o')) (w993658 a b l)
  have w469301 : ∀ l, w473844.Z.ξ l / w473844.Z.ξ b = w473844.w (w421540.v687809 l b') := fun l =>
    (eq_div_of_mul_eq w529691 (w473844.w197162 l b')).symm
  have w639332 : ∀ a l, aeval (fun l' => w473844.Z.ξ l' / w473844.Z.ξ b) (ω.c a b l) = coef a l :=
    fun a l => by
      rw [← w894379, w904455]
      congr 2
      funext o'
      cases o' with
      | none => exact w473844.w465335.symm
      | some l' => exact w469301 l'
  have w144612 : ∀ a l, coef a l ∈ φ.A ∧ v (φ.val (coef a l)) ≤ 2 ^ g * N ^ g ∧
      (IsNonarchimedean v → v (φ.val (coef a l)) ≤ N ^ g) := fun a l => by
    obtain ⟨hm, w573381⟩ := w921950 φ (fun o' => w473844.w (w703996 o')) (fun o' => (hw _).1) (w993658 a b l)
    refine ⟨hm, ?_⟩
    rw [w573381]
    refine w908925 v (w652545 a b l) _ hN1 fun o' => ?_
    cases o' with
    | none => exact (congrArg v ((hw _).2)).le.trans (le_max_right _ _)
    | some l' => exact (congrArg v (w349395 l')).le.trans ((w008990 l').trans hN1)
  let β : Fin ω.g → Option (Fin (r + 1)) → F := fun a κ => κ.elim 0 fun l =>
    φ.val (coef a l) * φ.val (w473844.w (U (some l)))
  let A : ℝ := (if IsNonarchimedean v then 1 else 2 ^ (g + 1)) * N ^ g
  have hA1 : 1 ≤ A := by
    simp only [A]
    split_ifs
    · simpa using one_le_pow₀ hN1
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hN1)
  have hβ : ∀ a κ, v (β a κ) ≤ A := fun a κ => by
    cases κ with
    | none => simpa [β] using zero_le_one.trans hA1
    | some l =>
      simp only [β, Option.elim, map_mul, A]
      have hc := w144612 a l
      have hu := (hU l).1
      split_ifs with w573381
      · rw [hu.2.2 w573381, mul_one, one_mul]
        exact hc.2.2 w573381
      · calc v (φ.val (coef a l)) * v (φ.val (w473844.w (U (some l)))) ≤ (2 ^ g * N ^ g) * 2 :=
            mul_le_mul hc.2.1 hu.2.1 (v.nonneg _) (by positivity)
          _ = 2 ^ (g + 1) * N ^ g := by ring
  have hW : ∀ a j, w577855 w473844.Z ω a j ∈ φ.A ∧
      φ.val (w577855 w473844.Z ω a j) = ∑ κ, β a κ * V κ j := by
    intro a j
    have w365541 : w577855 w473844.Z ω a j =
        ∑ l, coef a l * w473844.Z.D j (w473844.w (w421540.v687809 l b')) := by
      simp only [w577855]
      rw [w473844.Z.w687466 hρ ω w473844.eqns a b w529691 (w473844.Z.D j)]
      exact Finset.sum_congr rfl fun l _ => by rw [w639332, w469301]
    rw [w365541]
    obtain ⟨h1, h2⟩ := v082918 φ Finset.univ _ fun l => φ.A.mul_mem (w144612 a l).1 (hD j _)
    refine ⟨h1, h2.trans ?_⟩
    rw [Fintype.sum_option]
    simp only [β, Option.elim, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [φ.v939105 (w144612 a l).1 (hD j _), w221092]
    ring
  have hs' : aeval w473844.Z.ξ (w809924 θ qs) / w473844.Z.ξ b ^ e = w473844.w (w421540.v589447 b') := by
    rw [← w473844.w294728 b']
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ w529691)
  have w484773 : w473844.w (w421540.v589447 b') ≠ 0 := fun h => w909368 (by rw [h, φ.v767216])
  have hS : ∀ j, w473844.Z.w367199 (aeval w473844.Z.ξ (w809924 θ qs)) e b j ∈ φ.A ∧
      φ.val (w473844.Z.w367199 (aeval w473844.Z.ξ (w809924 θ qs)) e b j) = V none j := by
    intro j
    simp only [v963597.w367199, v963597.w466165, hs', Pi.smul_apply, smul_eq_mul]
    refine ⟨φ.A.mul_mem (hinv b') (hD j _), (φ.v939105 (hinv b') (hD j _)).trans ?_⟩
    have hi := φ.v939105 (hinv b') (hw (w421540.v589447 b')).1
    rw [inv_mul_cancel₀ w484773, φ.v511997] at hi
    simp only [V, U, Option.elim]
    rw [eq_inv_of_mul_eq_one_left hi.symm, div_eq_inv_mul]
  have hbound : ∀ α : Fin w473844.Z.n → Option (Fin (r + 1)) → F, (∀ i κ, v (α i κ) ≤ A) →
      v (Matrix.of fun i j => ∑ κ, α i κ * V κ j).det ≤
        (if IsNonarchimedean v then 1 else (G^[2] w473844.m : ℝ)) *
          N ^ (G^[2] w473844.m) * v (w105166 w473844.Z w473844.w φ (U ∘ L₀)) := by
    intro α hα
    have h := w215305 v α V (zero_le_one.trans hA1) hα (v.nonneg _) hmax
    obtain ⟨hc1, w009678⟩ := w623780 hG (g := g) hrm hgm hn
    have w462571 : (N ^ g) ^ w473844.Z.n ≤ N ^ (G^[2] w473844.m) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hN1 w009678
    have w646646 := v.nonneg (w105166 w473844.Z w473844.w φ (U ∘ L₀))
    simp only [A] at h
    split_ifs at h ⊢ with w573381
    · refine (h.2 w573381).trans ?_
      rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right w462571 w646646
    · refine h.1.trans ?_
      rw [Fintype.card_option, Fintype.card_fin, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ w462571 (by positivity) (by positivity)) w646646
      exact_mod_cast hc1
  refine ⟨U ∘ L₀, w713276, ?_, ?_, ?_⟩
  · refine Real.iSup_le (fun f => ?_) (by positivity)
    obtain ⟨f, hf⟩ := f
    simp only [v963597.w360413, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨I, rfl⟩ | ⟨⟨J, i₀⟩, rfl⟩
    · change v (φ.val (Matrix.of fun i => w577855 w473844.Z ω (I i)).det) ≤ _
      rw [(w722807 φ (Matrix.of fun i => w577855 w473844.Z ω (I i)) fun i j => (hW _ _).1).2]
      have hM : (Matrix.of fun i j => φ.val ((Matrix.of fun i => w577855 w473844.Z ω (I i)) i j)) =
          Matrix.of fun i j => ∑ κ, β (I i) κ * V κ j := by
        ext i j
        exact (hW _ _).2
      rw [hM]
      exact hbound _ fun i κ => hβ _ _
    · let α : Fin w473844.Z.n → Option (Fin (r + 1)) → F := fun i κ =>
        if i = i₀ then κ.elim 1 fun _ => 0 else β (J i) κ
      have hmem : ∀ i j, Matrix.updateRow (Matrix.of fun i => w577855 w473844.Z ω (J i)) i₀
          (w473844.Z.w367199 (aeval w473844.Z.ξ (w809924 θ qs)) e b) i j ∈ φ.A := by
        intro i j
        rw [Matrix.updateRow_apply]
        split_ifs
        exacts [(hS j).1, (hW _ _).1]
      change v (φ.val (Matrix.updateRow (Matrix.of fun i => w577855 w473844.Z ω (J i)) i₀
        (w473844.Z.w367199 (aeval w473844.Z.ξ (w809924 θ qs)) e b)).det) ≤ _
      rw [(w722807 φ _ hmem).2]
      have hM : (Matrix.of fun i j => φ.val (Matrix.updateRow
          (Matrix.of fun i => w577855 w473844.Z ω (J i)) i₀
          (w473844.Z.w367199 (aeval w473844.Z.ξ (w809924 θ qs)) e b) i j)) =
          Matrix.of fun i j => ∑ κ, α i κ * V κ j := by
        ext i j
        simp only [Matrix.of_apply, Matrix.updateRow_apply, α]
        split_ifs
        · rw [(hS j).2, Fintype.sum_option]
          simp
        · exact (hW _ _).2
      rw [hM]
      refine hbound α fun i κ => ?_
      simp only [α]
      split_ifs
      · cases κ with
        | none => simpa using hA1
        | some l => simpa using zero_le_one.trans hA1
      · exact hβ _ _
  · intro t
    cases h : L₀ t with
    | none => exact Or.inr ⟨b', rfl, by simp [U, h]⟩
    | some l =>
      refine Or.inl ⟨l, b', rfl, ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  · intro w573381 hθ t
    cases h : L₀ t with
    | none =>
      refine Or.inr ⟨b', by simp [U, h], ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      have hσ := hs.v526583 (z b / z o) fun l => z l / z b
      rw [show (fun i => z b / z o * (z i / z b)) = fun l => z l / z o from
        funext fun i => by field_simp] at hσ
      rw [(hw _).2]
      change v (aeval (fun l => z l / z o) (w809924 θ qs) / (z b / z o) ^ e) ≤ 1
      rw [hσ, mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero hzb w884877)), w904455]
      refine ((w908925 v hq _ le_rfl fun o' => ?_).2 w573381).trans (by simp)
      cases o' with
      | none => exact hθ
      | some l => exact w008990 l
    | some l =>
      left
      simp only [Function.comp_apply, h]
      exact (hU l).1.2.2 w573381

end w870827

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem w415681 {G : ℕ → ℕ} (hG : w767388 G) (w947525 : v074912.v602443 G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k}
    {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : w352902 ρ) (w270241 : w605312 g θ ρ ω)
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : v992012 g qs) {e : ℕ}
    (hs : (w809924 θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (w240261 : aeval z (w809924 θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀)
    (w473844 : w870827 G θ ρ μ qs e z o B m₀) :
    ∃ 𝒢 : Finset w473844.Z.K, Field.w133511 (G^[11] w473844.m) (fun t : w473844.T => w473844.w t) 𝒢 ∧
      (∀ j i, w473844.Z.D j (w473844.w i) ∈ 𝒢) ∧
      ∀ φ : w439130.V.v294081 w473844.Z.K F, w473844.Z.w794513 𝒢 z φ →
      (∀ i, w473844.w i ∈ φ.A ∧ φ.val (w473844.w i) = w034303 θ qs e z o i) →
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          ∃ I : Fin w473844.Z.n → w421540 r B, w105166 w473844.Z w473844.w φ I ≠ 0 ∧
            w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ v b ≤
              (if IsNonarchimedean v then 1 else (G^[2] w473844.m : ℝ)) *
                max 1 (v (algebraMap k F θ)) ^ (G^[2] w473844.m) * v (w105166 w473844.Z w473844.w φ I) ∧
            (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
                (I t = w421540.v687809 l b' ∨ I t = w421540.shift l b')) ∨
              ∃ b' : B, b'.1 = b ∧ I t = w421540.v589447 b') ∧
            (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (w473844.w (I t))) = 1 ∨
              ∃ b' : B, I t = w421540.v589447 b' ∧ v (φ.val (w473844.w (I t))) ≤ 1) := by
  classical
  have hgm : g ≤ w473844.m := ((hG.v269580 g).le.trans hm₀).trans w473844.w400744
  have hrm : r + 1 ≤ w473844.m := w270241.w849612.trans hgm
  have hD : ∀ j i, w473844.Z.D j (w473844.w i) ∈ (Finset.univ.image fun p : Fin w473844.Z.n × w421540 r B =>
      w473844.Z.D p.1 (w473844.w p.2)) ∪ Finset.univ.image fun b' : B => (w473844.w (w421540.v589447 b'))⁻¹ :=
    fun j i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))
  refine ⟨_, w473844.w887264 hG w947525 hrm, hD, fun φ w552858 hw v b hvb => ?_⟩
  exact w473844.w879583 hG hρ ω w270241.w735085 hq hs w240261 hB hgm hrm w473844.w804391 φ (w473844.w134389 ▸ w552858.1)
    (fun j i => w552858.2.1 _ (hD j i))
    (fun b' => w552858.2.1 _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b'))))
    hw v b hvb

end w618655

end w387988.w607049
