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
    w548559.ev K z (rename (fun v : v973332 (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [w548559.ev, aeval_rename]
  rfl

theorem w017704 {d : ℕ} {P : MvPolynomial (w548559.V d) K} (hP : P ∈ supported K {v : w548559.V d | v.2 ≤ m}) :
    ∃ Q : v129527 K (fun _ : Fin d => m + 1), rename (fun v : v973332 (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v w573381 => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP w573381
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}

theorem w445766 {P : MvPolynomial (w548559.V 2) K} (hP : w548559.v052606 B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ w548559.ev K (w548559.v089970 (B' b) ![u ^ e * u', l] + ε) P := by
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, w724196, hunit, hdvd⟩ := w548559.w724722 (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact w724196 _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have w292249 : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have w694585 : ∀ a, w548559.w265716 Φ 0 m (W a) := fun a j _ => by rw [w292249, zero_mul]; exact w724196 _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have w167635 : (fun i => W ((w548559.v089970 (B' b) ![u ^ e * u', l] + ε) i)) = w548559.v089970 (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + w548559.v089970 B (fun i => W (ε i)) i) := by
    rw [w548559.w228837, w548559.w240270, hB, w548559.v834731]
    funext i
    rw [Pi.add_apply, map_add, hW, w548559.v252849]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := w548559.w786859.v233583 (Z := W u) (S := ![W u', W l]) (η := w548559.v089970 B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (w694585 u) (by rw [w292249, hu])
    (fun i => by fin_cases i <;> exact w694585 _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => w548559.w265716.v089970 hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← w167635] at key
    have := w548559.w968919 φ (w548559.v089970 (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [w292249, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (w724196 c)
    convert h using 2
    push_cast; ring

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : v174850 dep) : ℕ := Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) I

theorem w410239 [Infinite k] {Q : v129527 K (fun _ : Fin 2 => m + 1)}
    (hP : w548559.v052606 B' m μ₁ μ₂ T (rename (fun v : v973332 (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : v174850 (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (w548559.v089970 (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : w300491 p (Fin 2) k[X] := w548559.v089970 (B' b) ![u ^ e * u', l] with hx
  set w : v973332 (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (w073250 p _ K Q)).coeff I := by
    rw [coeff_map, w258541]; rfl
  rw [hG]
  refine w548559.w179378 w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : w300491 p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have w379503 : ∀ v : v973332 (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := w445766 hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [w394340, v393700 x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [w379503]

end w357961.w560388.w846893.w295993
