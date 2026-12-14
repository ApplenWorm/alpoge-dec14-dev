module
public import P.M61414
public import P.M08846
public import P.M53636

@[expose] public section

noncomputable section
namespace w387988.w430892.w687076
open MvPolynomial w316152

private theorem w577217 {g q E C w355463 l b d J k K e Z D : ℕ} (hK : K = 16 * g ^ 3)
    (he : e = K * J + Z)
    (w400209 : 1 ≤ E) (hE : E ≤ 2 ^ g) (w094685 : 1 ≤ q) (hq : q ≤ 2 ^ g) (hd : d ≤ g)
    (hD : D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e)
    (w512847 : w355463 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < Z)
    (hk : l ^ k ≤ l * (C * D ^ d)) :
    w355463 * (l ^ (k + b)) ^ g < 2 ^ (e * (K + 1)) := by
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos w400209 _) (pow_pos (pow_pos w094685 _) _))
      (pow_pos (pow_pos w400209 _) _)
  have w432260 : D ≤ (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by
    calc D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e := hD
      _ ≤ (2 ^ g) ^ (3 * K + 2) * ((2 ^ g) ^ J) ^ K * ((2 ^ g) ^ 4) ^ e := by gcongr
      _ = (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by ring
  have hA : (C * D ^ d) ^ g ≤ C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by
    calc (C * D ^ d) ^ g = C ^ g * D ^ (d * g) := by ring
      _ ≤ C ^ g * D ^ (g * g) := by gcongr
      _ ≤ C ^ g * ((2 ^ g) ^ (3 * K + 2 + J * K + 4 * e)) ^ (g * g) := by gcongr
      _ = C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by ring
  have hJK : J * K ≤ e := by rw [he, mul_comm J]; exact Nat.le_add_right _ _
  have w354342 : e + g ^ 3 * (J * K + 4 * e) ≤ e * (K + 1) := by
    have h1 : g ^ 3 * (J * K) ≤ g ^ 3 * e := Nat.mul_le_mul_left _ hJK
    subst hK
    have key : ∀ G e J : ℕ, G * (J * (16 * G)) ≤ G * e →
        e + G * (J * (16 * G) + 4 * e) ≤ e * (16 * G + 1) :=
      fun G e J h => by nlinarith [h, Nat.zero_le (G * e)]
    exact key _ _ _ h1
  have w886162 : w355463 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < 2 ^ e :=
    w512847.trans_le ((he ▸ Nat.le_add_left Z (K * J)).trans Nat.lt_two_pow_self.le)
  calc w355463 * (l ^ (k + b)) ^ g = w355463 * l ^ (b * g) * (l ^ k) ^ g := by ring
    _ ≤ w355463 * l ^ (b * g) * (l * (C * D ^ d)) ^ g := by gcongr
    _ = w355463 * l ^ ((b + 1) * g) * (C * D ^ d) ^ g := by ring
    _ ≤ w355463 * l ^ ((b + 1) * g) * (C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J      * K + 4 * e))) := by gcongr
    _ = w355463 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) *
        2 ^ (g ^ 3 * (J * K + 4 * e)) := by ring
    _ < 2 ^ e * 2 ^ (g ^ 3 * (J * K + 4 * e)) := Nat.mul_lt_mul_of_pos_right    w886162 (by positivity)
    _ ≤ 2 ^ (e * (K + 1)) := by rw [← pow_add]; exact Nat.pow_le_pow_right      (by norm_num) w354342

private theorem w116270 {g : ℕ} (hg : 2 ≤ g) : g + 2 ≤ 2 ^ g := by
  have h1 : g - 2 < 2 ^ (g - 2) := Nat.lt_two_pow_self
  have h4 : 2 ^ (g - 2) * 2 ^ 2 = 2 ^ g := by rw [← pow_add, Nat.sub_add_cancel hg]
  omega

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : w725540 law V)

theorem w748071 (w795580 : w603568) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (w451795 : w874027 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (w157548 : v140306 (⊤ : AddSubgroup W))
    (w537724 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {w355463 : ℕ}
    (w734784 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ w355463 * m ^ g) (w713276 : ∃ w, φ w ≠ 0) :
    ∃ C₀ : ℕ, ∀ J : ℕ, 0 < J → ∃ ψ : Polynomial ℤ, ψ ≠ 0 ∧ ψ.natDegree ≤ 16 * g ^ 3 ∧
      (∀ i, |ψ.coeff i| < 2 ^ (16 * g ^ 3 * J + C₀)) ∧
      dim c (⇑(Polynomial.aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ) := by
  classical
  obtain ⟨C, w819175, hC⟩ := w018496 c w795580 φ
  obtain ⟨l, b, w₀, hl, w557862, -, w472461⟩ := w003761 φ w537724 w713276
  have hg : 2 ≤ g := by omega
  have hdim : dim c (Set.range φ) ≤ g := by
    have : dim c (Set.range φ) ≤ r + 1 := by unfold dim; exact Nat.findGreatest_le _
    omega
  have hE : w874027 law + 2 ≤ 2 ^ g := (Nat.add_le_add_right w451795 2).trans (w116270 hg)
  have w423175 : q ≤ 2 ^ g := (show q ≤ g by omega).trans Nat.lt_two_pow_self.le
  refine ⟨w355463 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1, fun J w513829 => ?_⟩
  set Z := w355463 * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1 with w512847
  set K := 16 * g ^ 3 with hK
  set e := K * J + Z with he
  set D := (w874027 law + 2) ^ (3 * K + 2) * (q ^ J) ^ K * ((w874027 law + 2) ^ 4) ^ e with hD
  have hD0 : 0 < D := by positivity
  set A := C * D ^ dim c (Set.range φ) with hA
  have w671926 : 0 < A := by positivity
  set k := Nat.log l A + 1 with hk
  have w093010 : A < l ^ k := Nat.lt_pow_succ_log_self hl.one_lt A
  have w976842 : l ^ k ≤ l * A := by
    rw [hk, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left l (Nat.pow_log_le_self l w671926.ne')
  obtain ⟨w, -, hw⟩ := w157548 (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  let B : AddSubgroup W :=
    { carrier := {x | l ^ (k + b) • x = 0}
      add_mem' := fun {x y} hx hy => by simp_all [smul_add]
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simp_all [smul_neg] }
  have : Finite B := (hfin _ (pow_ne_zero _ hl.ne_zero)).to_subtype
  have hB : ∀ x ∈ B, (s ^ J) x ∈ B := fun x hx => by
    change l ^ (k + b) • (s ^ J) x = 0
    rw [← map_nsmul, show l ^ (k + b) • x = 0 from hx, map_zero]
  have hwB : w ∈ B := by
    change l ^ (k + b) • w = 0
    rw [pow_add, mul_comm, ← smul_smul, hw, w557862]
  have hcard : Nat.card B < 2 ^ (e * (K + 1)) := by
    have h1 : Nat.card B ≤ w355463 * (l ^ (k + b)) ^ g := w734784 _ (pow_ne_zero _ hl.ne_zero)
    exact h1.trans_lt (w577217 hK he (by omega) hE (by omega) w423175 hdim hD (Nat.lt_succ_self _) w976842)
  obtain ⟨ψ, w774950, w404947, w313463, w692660⟩ := v071195 (s ^ J) B hB hwB K e hcard
  refine ⟨ψ, w774950, w404947, w313463, ?_⟩
  have w724196 : w550705 c ⇑(Polynomial.aeval (π ^ J) ψ) D :=
    w559048 c (Nat.one_le_pow _ _ (by omega)) (π ^ J)
      (fun _ _ h => w752520.w853192 c hπ J h) K e ψ w404947 w313463
  have hcomm : ∀ x, φ ((s ^ J) x) = (π ^ J) (φ x) := fun x => by
    simpa using (w974021 s π φ hφ (Polynomial.X ^ J) x).symm
  have ht₀ : Polynomial.aeval (π ^ J) ψ (φ w) = 0 := by
    rw [w974021 (s ^ J) (π ^ J) φ hcomm ψ w, w692660, map_zero]
  exact hC D (Polynomial.aeval (π ^ J) ψ).toAddMonoidHom hD0 w724196 (φ w) ⟨w, rfl⟩ ht₀
    (w093010.trans (w472461 k w hw))

end w387988.w430892.w687076
