import P.M09772
import P.M39030
import P.M25469
import P.M63703
import P.M37789
set_option autoImplicit false

namespace w858682.w025898
open MvPolynomial Set w456828 w456828.B w456828.B.Z w858682.M w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v126221 w439130.v734797
open w439130.V (v294081)
open Fintype (card)
theorem v273172 (k : ℕ) : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
attribute [local irreducible] w456828.w731930

theorem w632206 : w868753 := fun ι K F _ _ _ _ _ _ g β b P t ⟨τ, κ, _, _, Y, c, w397505, h⟩ => by
  obtain ⟨μ, R, -, n, r, k⟩ := w456828.v301926 ι τ κ F g g Y b c w397505
  have x : ∀ {j}, Le j (T 0 g) g := .v570375 (w433651 0 g)
  have l : w429958 g g ≤ T 8 g := by
    unfold w429958
    exact w560616 8 0 (.pow (.add (.add x x) .v952775) (.mul .v952775 (.pow (.add x .v952775) .v952775)))
  rw [h, h]
  exact k K β (fun o => n (t.1 μ o)) fun q m => t.2 q (w236634 (r q m).1 l) (r q m).2

variable {K σ : Type} [Field K] {z : v294081 K ℚ}
theorem w161593 (a : z.A) : z.val a = z.φ a := dif_pos a.2
theorem v098781 : z.val 0 = 0 := (w161593 0).trans (map_zero _)
theorem nz {c : K} (m : c ∈ z.A) (m' : c⁻¹ ∈ z.A) (o : z.val c = 0) : c = 0 := by_contra fun n => by
  have := congrArg z.φ (Subtype.ext (mul_inv_cancel₀ n) : (⟨c, m⟩ : z.A) * ⟨_, m'⟩ = 1)
  rw [map_mul, (w161593 ⟨c, m⟩).symm.trans o, zero_mul, map_one] at this
  exact zero_ne_one this
theorem w271110 {x : σ → K} {b : σ → ℚ} (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = b i) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval b P := by
  let x' : σ → z.A := fun i => ⟨x i, (v i).1⟩
  have w636913 : ((aeval x' P : z.A) : K) = aeval x P := w468006 z.A.subtype x' P
  rw [← w636913, w161593, w468006]
  exact ⟨(aeval x' P).2, congrArg (aeval · P) (funext fun i => (w161593 (x' i)).symm.trans (v i).2)⟩
theorem v121055 (x : σ → K) : ∃ (Ω : Type) (_ : Field Ω) (φ : Ω →+* K) (β : σ → Ω), φ ∘ β = x ∧ Subfield.closure (range β) = ⊤ := by
  let β : σ → Subfield.closure (range x) := fun i => ⟨x i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨_, inferInstance, Subfield.subtype _, β, rfl, top_unique fun a _ => ?_⟩
  obtain ⟨a', m, e⟩ := Subfield.closure_le (t := (Subfield.closure (range β)).map (Subfield.subtype _)).2
    (range_subset_iff.2 fun i => ⟨β i, Subfield.subset_closure ⟨i, rfl⟩, rfl⟩) a.2
  exact Subtype.ext e ▸ m
variable [CharZero K] (lc : v547350 z)
include lc
theorem v343061 (q : ℚ) : (q : K) ∈ z.A := by
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem _ _) (lc _ (natCast_mem _ _) (((w161593 (q.den : z.A)).trans (map_natCast _ _)).trans_ne (Nat.cast_ne_zero.2 q.den_ne_zero)))
def w537118 : Subalgebra ℚ K := ⟨z.A.toSubsemiring, v343061 lc⟩
theorem fin {a : K} (m : a ∈ z.A) (h : IsAlgebraic ℚ a) : a = (z.val a : ℚ) := by
  have m' := sub_mem m (v343061 lc (z.val a))
  refine sub_eq_zero.1 (nz m' ((w537118 lc).inv_mem_of_algebraic (x := ⟨_, m'⟩) (h.sub (isAlgebraic_algebraMap (z.val a)))) ?_)
  have e : ∀ q : ℚ, z.φ ⟨q, v343061 lc q⟩ = q := fun q => eq_ratCast (z.φ.comp ((Rat.castHom K).codRestrict z.A (v343061 lc))) q
  exact (w161593 ((⟨a, m⟩ : z.A) - (⟨_, v343061 lc (z.val a)⟩ : z.A))).trans (by rw [map_sub, e, ← w161593, sub_self])
omit lc

theorem w620623 : w496632 := by
  intro ι _ b S k G hk hG a e
  classical
  have w122443 := w433651 2 k
  have w067630 : 65536 ≤ T 2 k := w896229 2 k
  choose ρ w804524 r d using fun i => w472507.w051283 ℚ S _ (b i) k (fun h => e (w979580 h (w718892 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι → K) (z : v294081 K ℚ), v547350 z ∧
      (∀ i, x i ∈ z.A ∧ z.val (x i) = b i) ∧ (∀ i ∉ S, aeval (fun o : Option S => o.elim (x i) fun t : S => x t) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ fun t : S => x t := by
    obtain ⟨K, _, c, x, z, lc, v, s, i⟩ := Z.lift (π := Empty) (Sum.elim b Empty.elim) ρ r d
    exact ⟨K, _, c, x ∘ .inl, z, lc, fun i => v (.inl i), s, i.comp Sum.inl Sum.inl_injective⟩
  have A : ∀ i, w854558 (T 2 k) (fun t : S => x t) (x i) := fun i => if m : i ∈ S then w979580 (w103022 (fun t : S => x t) ⟨i, m⟩) (by omega) else
    ⟨ρ i, fun o => d i (by simp [o]), w236634 (w804524 i) (w560616 1 1 (Le.mul (j := 0) (.v570375 (v273172 k)) (.v570375 (w433651 1 k)))), s i m⟩
  have c : card S + card ι ≤ T 2 k := by
    have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
    omega
  have w285451 := fun i => w271110 (z := z) (x := fun o : Option S => o.elim (x i) fun t : S => x t) (b := fun o => o.elim (b i) fun t : S => b t)
    (by rintro (_ | t) <;> exact v _) (pderiv none (ρ i))
  have ty : ∀ R, v992012 G R → aeval b R = 0 → aeval x R = 0 := fun R w595790 h => by_contra fun n => n (nz (w271110 v R).1
    (w946645 lc v (ε := Subtype.val) ⟨i, c.trans hG, fun i => w979580 (A i) hG⟩ (fun h => e (w979580 h (w459084 (by omega) le_rfl)))
      ⟨1, R, w747348, w595790, n, by rw [map_one, mul_inv_cancel₀ n]⟩) ((w271110 v R).2.trans h))
  obtain ⟨Ω, _, φ, β, rfl, top⟩ := v121055 x
  have := φ.charZero
  have tr : ∀ i (P : MvPolynomial _ ℤ), φ (aeval (fun o : Option S => o.elim (β i) fun t : S => β t) P) =
      aeval (fun o : Option S => o.elim ((φ ∘ β) i) fun t : S => (φ ∘ β) t) P := fun i P => (w468006 φ _ P).trans (by rw [w320933]; rfl)
  have w205191 : AlgebraicIndependent ℚ fun t : S => β t := .of_comp φ.toRatAlgHom i
  have w033865 : ∀ i, w854558 (T 2 k) (fun t : S => β t) (β i) := fun i => (A i).imp fun H h => ⟨h.1, h.2.1, (map_eq_zero φ).1 ((tr i H).trans h.2.2)⟩
  have al : ∀ a : Ω, w123946 (range fun t : S => β t) a := fun a => Subfield.closure_induction (p := fun a _ => w123946 (range fun t : S => β t) a)
    (by rintro _ ⟨i, rfl⟩; obtain ⟨H, o, -, h⟩ := w033865 i; exact w084747 h (lead w205191 o)) isAlgebraic_one (fun _ _ _ _ => .add) (fun _ _ => .neg)
    (fun _ _ => .inv) (fun _ _ _ _ => .mul) (top.ge (Subfield.mem_top a))
  have tb : IsTranscendenceBasis ℚ fun t : S => β t :=
    ⟨w205191, fun s h => ((w390991.1 w205191).isTranscendenceBasis_iff_isAlgebraic.2 ⟨al⟩).2 s (w390991.1 h)⟩
  choose D hD using fun s : S => w740347.w196953.w916372 tb (Pi.single s 1)
  refine ⟨Ω, inferInstance, this, β, top_unique fun a _ => Subfield.closure_le (t := (IntermediateField.adjoin ℚ (range β)).toSubfield).2
    (IntermediateField.subset_adjoin _ _) (top.ge (Subfield.mem_top a)), fun a h => ?_, ⟨w205191, c, w033865⟩, fun f h => ?_,
    fun R w595790 h => (map_eq_zero φ).1 ((w468006 φ β R).trans (ty R w595790 h))⟩
  · have m : a ∈ (w537118 lc).comap φ.toRatAlgHom := v537254 ρ top al D hD (fun i m => (map_eq_zero φ).1 ((tr i _).trans (s i m)))
      (fun i o => d i (by rw [← (w285451 i).2, ← tr, o, map_zero, v098781])) (fun i => (v i).1) (fun i => show φ _ ∈ z.A by
        rw [map_inv₀, tr]; exact lc _ (w285451 i).1 ((w285451 i).2.trans_ne (d i))) h
    exact IntermediateField.mem_bot.2 ⟨z.val (φ a), φ.injective ((map_ratCast φ _).trans (fin lc m (h.algHom φ.toRatAlgHom)).symm)⟩
  · rw [← (w271110 v f).2, ← w468006, h, map_zero, v098781]

end w858682.w025898
