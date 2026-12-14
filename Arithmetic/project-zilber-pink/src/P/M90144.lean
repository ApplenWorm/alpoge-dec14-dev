module
public import P.M44118
public import Q.M63779

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w295993
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem w394340 {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : w300491 p (Fin d) S)
    (Q : v129527 K (fun _ : Fin d => m + 1)) :
    w548559.ev K z (rename (fun v : v973332 (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q :=
  aeval_rename _ _ _

theorem w017704 {d : ℕ} {P : MvPolynomial (w548559.V d) K}
    (hP : P ∈ supported K {v : w548559.V d | v.2 ≤ m}) :
    ∃ Q : v129527 K (fun _ : Fin d => m + 1),
      rename (fun v : v973332 (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v w573381 => ?_
  exact ⟨⟨v, Nat.lt_succ_of_le (mem_supported.1 hP w573381)⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type}
  {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)} {μ₁ μ₂ T : ℕ}

theorem w445766 {P : MvPolynomial (w548559.V 2) K} (hP : w548559.v052606 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣
      w548559.ev K (w548559.v089970 (B' b) ![u ^ e * u', l] + ε) P := by
  rcases lt_or_ge (μ₁ * e) (μ₂ + 2 * T * e) with hM | hM
  · simp [Nat.sub_eq_zero_of_le hM.le]
  obtain ⟨Φ, hΦ, hF0, hU, w157548⟩ := w548559.w724722 (0 : k)
  simp only [map_zero, sub_zero] at hΦ w157548
  refine w157548 _ _ ?_
  haveI := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k)
  change φ (w548559.ev K _ P) ∈ _
  rw [w548559.w968919]
  set W := WittVector.map (p := p) (φ : k[X] →+* RatFunc k) with hW
  have hk (c : K) : algebraMap K (RatFunc k) c ∈ Φ.F 0 :=
    IsScalarTower.algebraMap_apply K k[X] (RatFunc k) c ▸ hF0 _
  have w694585 (a) : w548559.w265716 Φ 0 m (W a) := fun j _ => by rw [zero_mul]; exact hF0 (a.coeff j)
  have w360091 (i j) : (W (ε i)).coeff j ∈ Φ.F (-((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j) := by
    obtain ⟨c, hc⟩ := hε i j
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (hF0 c)
    rw [← map_pow (algebraMap k[X] (RatFunc k)), ← map_mul, ← hc] at h
    rw [show -((e + m + 1 : ℕ) : ℤ) * (p : ℤ) ^ j = ((e + m + 1) * p ^ j : ℕ) * -1 + 0 by
      push_cast; ring]
    exact h
  have w167635 : (fun i => W ((w548559.v089970 (B' b) ![u ^ e * u', l] + ε) i)) = w548559.v089970 (B' b)
      (fun i => W u ^ ![e, 0] i * ![W u', W l] i + w548559.v089970 B (fun i => W (ε i)) i) := by
    rw [w548559.w228837, w548559.w240270, hB, w548559.v834731]
    funext i
    rw [Pi.add_apply, map_add, hW, w548559.v252849]
    congr 2
    funext i
    fin_cases i <;> simp
  have hsum : ∑ i, ![e, 0] i = e := by simp [Fin.sum_univ_two]
  have key := w548559.w786859.v233583 (Z := W u) (S := ![W u', W l]) (η := w548559.v089970 B fun i => W (ε i))
    (e := ![e, 0]) (i0 := 0) (E := e + m + 1) hΦ hk hP b he (fun i => by fin_cases i <;> simp)
    (w694585 u) (show algebraMap k[X] (RatFunc k) (u.coeff 0) = _ by rw [hu])
    (fun i => by fin_cases i <;> exact w694585 _) (fun i => by fin_cases i; exacts [hU _ hu', hU _ hl])
    (fun i => w548559.w265716.v089970 hk B (fun i j _ => w360091 i j) i) (by rwa [hsum])
  rw [hsum, ← w167635] at key
  exact key

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : v174850 dep) : ℕ :=
  Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) I

theorem w410239 [Infinite k] {Q : v129527 K (fun _ : Fin 2 => m + 1)}
    (hP : w548559.v052606 B' m μ₁ μ₂ T (rename (fun v : v973332 (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : v174850 (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (w548559.v089970 (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  let w : v973332 (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp only [w, wt, Finsupp.weight_apply, Finsupp.mul_sum, smul_eq_mul]
    exact Finsupp.sum_congr fun v _ => by ring
  have hG : ev K _ (w548559.v089970 (B' b) ![u ^ e * u', l]) (D p K I Q) = (MvPolynomial.map
      (ev K _ (w548559.v089970 (B' b) ![u ^ e * u', l])).toRingHom (w073250 p _ K Q)).coeff I := by
    rw [coeff_map, w258541]
    rfl
  rw [← hwt, hG]
  refine w548559.w179378 w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : w300491 p (Fin 2) k[X] := fun i => WittVector.mk p fun j => if h : j < m + 1 then
    Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have w998105 (i j) : Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j := by
    rw [hε, WittVector.coeff_mk]
    split_ifs <;> simp
  have w220495 (J : v174850 (fun _ : Fin 2 => m + 1)) : ev K _ ε (monomial J 1) =
      ∏ v ∈ J.support, (Polynomial.X ^ w v * Polynomial.C (ξ v)) ^ J v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hε, WittVector.coeff_mk, dif_pos v.2]
    all_goals rfl
  have hdvd := w445766 hP b hB he hu hu' hl w998105
  rw [w394340, v393700 _ ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  rw [w220495]
  all_goals rfl

end w357961.w560388.w846893.w295993
