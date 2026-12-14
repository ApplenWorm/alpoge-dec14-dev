import P.M92253
import P.M69088
import P.M42012
import P.M95820
import P.M84981

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w164232
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv w932892 w277309 v083616 v159054 v836415 w015331)
open w234091 (w014140 w608540 w125699 w917721 w587449 w825642 w964141 v674970)
open w234091.w566471 (w772619)
open w380013.K (w991203 w518282 w840396 w991288 w257436 w912113 w994164)
variable {D : w063846} {n d M N Q p j : ℕ} {α β β' : w427199 D.n ℚ} {γ δ : w473129 D.n} {y y' : w295602 D.n ℝ} {V : ValuationSubring ℂ} {v : v921748 p}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem w770691 (h : w274932 P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : w274932 Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem w594107 (k : ∀ p V, P p V) : w274932 P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem w283471 (h : w274932 P) (k : w274932 Q) : w274932 fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem w858985 {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, w274932 (P i)) : w274932 fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
end
theorem v791575 (l : V.valuation p < 1) (c : d.Coprime p) : V.valuation d = 1 := by
  refine ((V.valuation_le_one_iff _).2 (natCast_mem V d)).eq_of_not_lt fun k => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 c
  have i : ∀ (a : ℤ) (x : ℂ), V.valuation x < 1 → V.valuation (a * x) < 1 := fun a x h => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (intCast_mem V a))).trans_lt h
  have := V.valuation.map_add_lt (i a _ k) (i b _ l)
  rw [show (a * d + b * p : ℂ) = 1 by exact_mod_cast e, map_one] at this
  exact lt_irrefl _ this
theorem v049065 {u x : ℂ} (h : V.valuation u = 1) (a : u * x ∈ V) : x ∈ V := by
  rwa [← V.valuation_le_one_iff, map_mul, h, one_mul, V.valuation_le_one_iff] at a
theorem w401398 (h : 0 < d) : w274932 fun p _ => d.Coprime p := ⟨d, h, fun _ a b _ _ => (a.coprime_iff_not_dvd.2 b).symm⟩
theorem w152416 {c : ℂ} (h : IsAlgebraic ℚ c) : w274932 fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine w770691 (w401398 (Int.natAbs_pos.2 d0)) fun p V _ l a => v049065 (v791575 l a) ?_
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.smul d.sign).tower_top (A := V))
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, Int.cast_natCast] at e
  exact e ▸ w.2
theorem w751940 (h : γ ∈ D.w499190 M) : w217210 M γ.1 1 := (w257436.1 h).2
theorem w784756 (h : γ ∈ D.w499190 N) (c : w217210 M γ.1 1) : γ ∈ D.w499190 M := w257436.2 ⟨(w257436.1 h).1, c⟩
theorem w456559 {n : ℕ} {A : w427199 n ℤ} (c : w217210 M A 1) (e : ℕ) : w217210 M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact w608540
  | succ e a => simpa [pow_succ] using w587449 a c
theorem w722621 {n : ℕ} (a : M ∈ w015331 n p) (b : N ∈ w015331 n p) : M * N ∈ w015331 n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem w619242 {n : ℕ} (a : M ∈ w015331 n p) (j : ℕ) : M ^ j ∈ w015331 n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem w336578 (n : ℕ) (h : 0 < Q) : w274932 fun p _ => Q ∈ w015331 n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem v121985 {n : ℕ} (hp : p.Prime) (a : M ∈ w015331 n p) {A B : w427199 n ℤ} (c : w217210 M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ w217210 M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (w825642 (Dvd.intro_left _ rfl) c)
    have c' := w014140.1 (w825642 (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have w694113 : w217210 l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := w014140.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => w456559 (w825642 q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : w427199 n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact w456559 w694113 e i j)
        (by rw [pow_mul]; exact w456559 e2 _ i j)
section
variable {C : D.v410370} {σ : ℂ ≃+* ℂ} {u u' : ℕ → w427199 D.n ℤ}
theorem w530497 (m : C.w180751 σ y y' u) (h : γ ∈ D.w499190 3) : C.w180751 σ y (v089970 γ y') fun N => γ.1 * u N := ((v674970 D (w964141 C) σ y y' u m).2.2.1 γ h).1
theorem w355095 {z : w295602 D.n ℝ} (m : C.w180751 σ y y' u) (m' : C.w180751 σ y z u') :
    ∃ β ∈ D.w499190 3, z = v089970 β y' ∧ ∀ N, 0 < N → w217210 N (u' N) (β.1 * u N) := by
  simpa using (v674970 D (w964141 C) σ y y' u m).2.1 1 (one_mem _) z u' ((v286093.v834731 y).symm ▸ m')
theorem w246875 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.w180751 σ y y' u) (c : w217210 M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (w772619 ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem w657491 (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.w180751 σ y y u ∧ w217210 M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (w246875 p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using w530497 m (w912113 d a), by simpa using w587449 (w751940 a) c⟩
end
theorem w828527 (w109143 : w810138.F.w410957) (w059456 : F.w406020) (w858088 : F.w600746) (c2 : F.w171972) : w481760 := fun D C c M cm p d => by
  let S : Set ℂ := {C.ζ 3, C.ζ M} ∪ .range fun q : _ × _ => C.θ M c q.1 / C.θ M c q.2
  have := ((Set.toFinite _).union (Set.finite_range _) : S.Finite).to_subtype
  refine ⟨.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ h => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨q, rfl⟩)
    exacts [(C.base 3 three_pos dvd_rfl).2.isIntegral, (C.base M p d).2.isIntegral,
      (mem_algebraicClosure_iff.1 (w234091.v747052.w183156 w109143 w059456 w858088 C p d cm _ _)).isIntegral]
  replace h := fun a m => h a (IntermediateField.subset_adjoin ℚ S m)
  obtain ⟨u, m, k⟩ := w657491 p d (h _ (.inl (.inr rfl))) cm.1 fun i j => h _ (.inr ⟨(i, j), rfl⟩)
  refine ⟨h _ (.inl (.inl rfl)), ⟨u, m⟩, fun u' m' => w917721 ?_ k⟩
  obtain ⟨β, a, b, e⟩ := w355095 m m'
  simpa [w240050.w707307.v456095 c2 a cm.1 b.symm] using e M p

def w385141 (V : ValuationSubring ℂ) (r : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ w ∈ V, z = r * w}
  add_mem' := by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, zero_mem _, (mul_zero _).symm⟩
  neg_mem' := by rintro _ ⟨a, h, rfl⟩; exact ⟨_, neg_mem h, (mul_neg _ _).symm⟩
abbrev w626589 : w427199 n ℚ →+* w427199 n ℂ := (Rat.castHom ℂ).mapMatrix
abbrev w210557 : w427199 n ℤ →+* w427199 n ℚ := (Int.castRingHom ℚ).mapMatrix
def w858857 : w473129 n →* w427199 n ℚ := (w210557 (n := n)).toMonoidHom.comp (Units.coeHom _)
section
variable {r a z : ℂ} {A : w427199 n ℂ} {x : w295602 n ℂ}
theorem w837436 (h : a ∈ V) (k : z ∈ w385141 V r) : a * z ∈ w385141 V r := let ⟨_, b, e⟩ := k; ⟨_, mul_mem h b, by rw [e, mul_left_comm]⟩
theorem w101927 (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ w385141 V r) (i) : (A *ᵥ x) i ∈ w385141 V r :=
  sum_mem (t := .univ) fun j _ => w837436 (h i j) (k j)
theorem w269145 (h : ∀ i k, A i k ∈ w385141 V r) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ w385141 V r :=
  sum_mem (t := .univ) (f := fun j => A i j * x j) fun j _ => mul_comm (x j) _ ▸ w837436 (k j) (h i j)
theorem w807672 (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ V :=
  sum_mem (t := .univ) fun j _ => mul_mem (h i j) (k j)
theorem w449319 (A : w427199 n ℤ) (i k) : w626589 (w210557 A) i k ∈ V := by simp
theorem w244208 {A B : w427199 n ℤ} (c : w217210 N A B) (i k) : (w626589 (w210557 A) - w626589 (w210557 B)) i k ∈ w385141 V N :=
  let ⟨w, e⟩ := c i k; ⟨w, intCast_mem V w, by simpa using congrArg (Int.cast : ℤ → ℂ) e⟩
theorem w468747 {G : Type} [Group G] (f : G →* w427199 n ℚ) (g : G) : f g⁻¹ = (f g)⁻¹ :=
  (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
theorem w827376 (α : w427199 n ℚ) (x : w295602 n ℚ) : v337716 (w729349 (α *ᵥ x)) = w626589 α *ᵥ v337716 (w729349 x) := funext fun i => by simp [v337716, w729349, mulVec, dotProduct]
end
def w176945 (D : w063846) (x : w295602 D.n ℂ) : Prop := ∀ y ∈ D.X, D.w046811 y *ᵥ x = 0
def w847486 (V : ValuationSubring ℂ) (β : w427199 D.n ℚ) : Prop := ∀ x, (∀ i, x i ∈ V) → w176945 D x → ∀ i, (w626589 β *ᵥ x) i ∈ V
variable {x : w295602 D.n ℂ}
theorem w741378 : w932892 v D j α β ↔ ∀ x, (∀ i, x i ∈ v.V) → w176945 D x → ∀ i, (w626589 α *ᵥ x - w626589 β *ᵥ x) i ∈ w385141 v.V (p ^ j : ℕ) := by
  simp only [← sub_mulVec, ← map_sub, Nat.cast_pow]; rfl
theorem w257794 : w932892 v D j α 1 ↔ ∀ x, (∀ i, x i ∈ v.V) → w176945 D x → ∀ i, (w626589 α *ᵥ x - x) i ∈ w385141 v.V (p ^ j : ℕ) := by
  simp only [w741378, map_one, one_mulVec]
theorem w061472 {A B : w427199 D.n ℤ} (c : w217210 (p ^ j) A B) : w932892 v D j (w210557 A) (w210557 B) :=
  w741378.2 fun x a _ => sub_mulVec (w626589 (w210557 A)) _ x ▸ w269145 (w244208 c) a
theorem w302944 (h : L.w954675 D.L α) : L.w954675 D.L (w626589 α) := fun y => by
  have e : ∀ x, w626589 (ad D.L ℚ x) = ad D.L ℂ (v337716 (w729349 x)) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, v337716, w729349]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.w963047, L.w963047, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg w626589 (h (Pi.single i 1))
  rw [map_mul, map_mul, e, e, w827376, show v337716 (w729349 (Pi.single i 1)) = Pi.single i 1 from funext fun k => by
    by_cases c : k = i <;> simp [v337716, w729349, c]] at this
  rw [mulVec_smul, L.w758509, L.w758509, mul_smul_comm, smul_mul_assoc, this]
theorem w951635 (h : α * β = 1) (x : w295602 D.n ℂ) : w626589 α *ᵥ w626589 β *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, h, map_one, one_mulVec]
theorem w393532 (h : w940399 D D d α) (c : w176945 D x) : w176945 D (w626589 α *ᵥ x) := fun y u => by
  have t : w626589 α⁻¹ *ᵥ v337716 y = v337716 (v159054 α⁻¹ y) := funext fun i => by simp [v159054, v337716, mulVec, dotProduct]
  rw [w063846.w046811, ← w951635 (w518282 h) (v337716 y), ← (w302944 h.2.1.1).w059037, t]
  exact (congrArg _ (c _ ((w991288 h).2.1.2 y u))).trans (mulVec_zero _)
theorem w854009 {a : w295602 D.n ℚ} : w176945 D (v337716 (w729349 a)) ↔ ∀ y ∈ D.X, w234091.w776185 D y a := forall₂_congr fun y _ => by
  rw [w063846.w046811, L.w108612, ← L.w801708, w234091.w776185, funext_iff, funext_iff]; simp [v337716]
theorem w361182 (h : γ ∈ D.w499190 M) : w940399 D D 1 (w858857 γ) := w380013.K.w316940 h
theorem w206662 (h : w940399 D D d α) (c : d.Coprime p) : w847486 v.V α := fun _ a _ => w807672 (fun i k => v049065 (v791575 v.lt c) (by
  obtain ⟨A, e⟩ := (w991203.1 h).2.2.2.2.1
  have := w449319 (V := v.V) A i k
  rw [show w210557 A = _ from e] at this
  simpa using this)) a
theorem w280227 (p0 : p ≠ 0) (h : w940399 D D d β) (k : w847486 v.V β) (k' : w847486 v.V β⁻¹) (a : w940399 D D N α) (o : w932892 v D j α 1) :
    w932892 v D j (β⁻¹ * α * β) 1 := w257794.2 fun x m c i => by
  choose w hw e using w257794.1 o _ (k x m c) (w393532 h c)
  replace e : w626589 α *ᵥ w626589 β *ᵥ x - w626589 β *ᵥ x = ((p ^ j : ℕ) : ℂ) • w := funext e
  refine ⟨_, k' w hw (fun y u => (smul_eq_zero.1 ?_).resolve_left ((Nat.cast_ne_zero (R := ℂ)).2 (pow_ne_zero j p0))) i,
    congrFun (g := ((p ^ j : ℕ) : ℂ) • w626589 β⁻¹ *ᵥ w) ?_ i⟩
  · rw [← mulVec_smul, ← e, mulVec_sub, w393532 a (w393532 h c) y u, w393532 h c y u, sub_zero]
  · rw [← mulVec_smul, ← e, mulVec_sub, w951635 (w840396 h), map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec]
def w589827 (v : v921748 p) (D : w063846) (M j : ℕ) : Subgroup (w473129 D.n) where
  carrier := v836415 v D M j
  mul_mem' {γ δ} a b := ⟨mul_mem a.1 b.1, w257794.2 fun x m c i => by
    have := add_mem (w101927 (w449319 γ.1) (w257794.1 b.2 x m c) i) (w257794.1 a.2 x m c i)
    rw [mulVec_sub, mulVec_mulVec, ← map_mul] at this
    exact (congrArg (· ∈ _) ((sub_add_sub_cancel _ _ _).trans (congrArg (fun t => (w626589 t *ᵥ x - x) i) (w858857.map_mul γ δ).symm))).mp this⟩
  one_mem' := ⟨one_mem _, (map_one w210557) ▸ w061472 w608540⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, w257794.2 fun x m c i => by
    have := neg_mem (w101927 (w449319 γ⁻¹.1) (w257794.1 a.2 x m c) i)
    rwa [mulVec_sub, w951635 (α := w210557 γ⁻¹.1) (β := w277309 γ.1) (L.w619373 γ).2, Pi.sub_apply, neg_sub] at this⟩
theorem w668241 (h : γ ∈ D.w499190 (M * p ^ j)) : γ ∈ v836415 v D M j :=
  ⟨w912113 (Dvd.intro _ rfl) h, (map_one w210557) ▸ w061472 (w825642 (Dvd.intro_left _ rfl) (w751940 h))⟩
theorem w868543 (p0 : p ≠ 0) (h : w940399 D D d α) (c : d.Coprime p) (u : δ ∈ v836415 v D (M * d ^ 2) j) :
    ∃ γ ∈ v836415 v D M j, α⁻¹ * w858857 δ * α = w858857 γ :=
  let ⟨γ, a, e⟩ := w994164 h u.1
  ⟨γ, ⟨a, (show w277309 γ.1 = α⁻¹ * w858857 δ * α from e) ▸ w280227 p0 h (w206662 h c) (w206662 (w991288 h) c) (w361182 u.1) u.2⟩, e.symm⟩

variable {T : w534253} {o : w057085 T D} {m : T.w558391} {C : D.v410370} {g : T.G} {A : Subgroup T.G} {f : T.R}
def v024928 (o : w057085 T D) (S : Subgroup (w473129 D.n)) : Subgroup T.G where
  carrier := {g | ∃ γ ∈ S, o.mat g = w858857 γ}
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, by rw [map_mul, map_mul, b, d]⟩
  one_mem' := ⟨1, one_mem _, by rw [map_one, map_one]⟩
  inv_mem' := fun ⟨_, a, b⟩ => ⟨_, inv_mem a, by rw [w468747, w468747, b]⟩
theorem w868153 (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.w499190 M, o.mat g = w858857 γ := by
  rw [is.w499190 g]; simp only [Matrix.one_mul, Matrix.mul_one]; rfl
theorem w170928 : Function.Injective (w858857 : w473129 n → _) := fun _ _ e => Units.ext (w380013.K.w096662 e)
theorem w452437 (o : w057085 T D) (h : γ ∈ D.w499190 M) : ∃ g, o.mat g = w858857 γ := (o.inj.2 _).2 ⟨1, w361182 h⟩
theorem w454632 (l : w794411 v o M j A) (e : o.mat g = w858857 γ) : g ∈ A ↔ γ ∈ v836415 v D M j :=
  (l g).trans ⟨fun ⟨_, a, b⟩ => w170928 (e.symm.trans b) ▸ a, fun a => ⟨γ, a, e⟩⟩
theorem w152863 (e : o.mat g = w858857 γ) (x : T.X) : o.pr (g • x) = v089970 γ (o.pr x) := by rw [o.eqv, e]; exact w380013.K.w149260 γ _
theorem w053239 (m : T.w558391) (i : m.κ) : m.z i ∈ T.v062926 m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem w735624 (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem v709014 (op : A ∈ T.Op) (le : A ≤ m.Γ) (h : ∀ f ∈ T.v062926 A, T.ρ g f = f) (x : T.X) : ∃ a ∈ A, g • x = a • x :=
  m.sep A op le x _ fun f r => (congrArg (T.ev (g • x)) (h f r).symm).trans (T.w231077 g f x)
end w581521.w243304.w164232
