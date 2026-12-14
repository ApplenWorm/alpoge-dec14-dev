import P.M63054
import P.M18682
import P.M06784
import P.M18030
set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w056784
open w810138 w228282 NumberField
open w299695 (w524132 E w633640)
open w228282.w642562 (w870640 w536022 w022064)
def w494990 : Prop := ∀ g M c 𝒯, w228282.w767388 g M c 𝒯 → ∀ (r : ℕ) (𝔲 : w228282.Sub r) R, w524132 R → g ≤ R → r ≤ R → M ≤ R →
  (∀ S ∈ 𝔲, S.IsSymm) → w591806 𝔲 R → ∃ D : v974137 g r M 𝔲, D.n ≤ E 4 R ∧ ∀ i, (D.α i).degree ≤ E 4 R
def w955659 : Prop := w656811 6 fun g r M 𝔲 D R => ∀ p ∈ w982834 g r, ∃ T ∈ w228282.v460018 (v482476 g 𝔲) p, w536022 M 𝔲 T ∧
  ∀ (k : w870640) [NumberField k], w642562.w882505 M ∈ k → (∀ i, w022064 (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (w022064 (w228282.co M T) i)) ∧ (w642562.w773707 k (w022064 (w228282.co M T))).ncard ≤ E 9 R
def w335099 : Prop := ∀ (g r : ℕ) (𝔲 : w228282.Sub r) R, w591806 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, w155687 A) → w117227 𝔩 N →
  w117227 (v482476 g 𝔲 ⊔ 𝔩) (N + R)
theorem w863139.w641148 {k g r M R : ℕ} (l : v080436 k g M) (h : w863139 g r M R) : w524132 R ∧ g ≤ R ∧ r ≤ R ∧ M ≤ R :=
  ⟨(l.w744622.E 95).mono h.1, by have := h.2; omega, by have := h.2; omega, (w633640 95 M).trans h.1⟩
end w056784

namespace w228282.w556393
open Matrix Complex w810138
open w299695 (E w524132 Le)
variable {g r : ℕ}
theorem w684163 {𝔩 : Lie (g + r)} {N : ℕ} (h : w591806 𝔩.toSubmodule N) : w117227 𝔩 N :=
  ⟨1, fun _ => one_mulVec _, h.trans (Submodule.span_mono fun A ⟨a, B, b, e⟩ => ⟨a, B, b, by
    rw [_root_.inv_one, show v886128 (1 : w467740 (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
      Matrix.one_mul, Matrix.mul_one]; exact e⟩)⟩
theorem w455331 (m1 : w819929) {𝔲 : Sub r} {X : ℕ} (h : w591806 𝔲 X) : w591806 (v482476 g 𝔲).toSubmodule X := fun A hA => by
  obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  refine push (s := {A ∈ (v482476 g 𝔲).toSubmodule | w378386 X A}) h
    (w906864 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _)
    (fun B b m => ⟨((m1 g r).2.2.1 𝔲 _).2 ⟨_, m, rfl⟩, w534772.2 fun i j => ?_⟩) S hS
  change ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = v602622 0 0 0 (w973183 ℚ B) i j
  obtain ⟨x | x | x, rfl⟩ := (w694113 g r).surjective i <;> obtain ⟨y | y | y, rfl⟩ := (w694113 g r).surjective j <;>
    first | (refine ⟨0, by simp, ?_⟩; simp [v602622, w683382]; done) | exact ⟨B x y, b x y, by simp [v602622, w683382]⟩
theorem w191975 {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U : Submodule ℚ (Matrix m n ℚ)}
    {N : ℕ} (h : w591806 U N) (H : AddSubgroup (Matrix m n ℤ)) (hH : ∀ z, w973183 ℚ z ∈ U →
      (∀ i j, |z i j| ≤ (2 * (Fintype.card (m × n) * w091031 (m × n) N) : ℕ)) → z ∈ H) (a) (ha : w973183 ℚ a ∈ U) : a ∈ H := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i j, |a i j| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : m × n => (a p.1 p.2).natAbs).bddAbove
    exact ⟨B, fun i j => by rw [← Int.natCast_natAbs]; exact_mod_cast hB ⟨(i, j), rfl⟩⟩
  induction B generalizing a with
  | zero => exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 (Nat.zero_le _))
  | succ B ih =>
    by_cases c : B + 1 ≤ 2 * (Fintype.card (m × n) * w091031 (m × n) N)
    · exact hH a ha fun i j => (hB i j).trans (Nat.cast_le.2 c)
    obtain ⟨z, w617143, w020316⟩ := v189190 h ((w821985 ℝ U).smul_mem 2⁻¹ (w706163 ha))
    generalize Fintype.card (m × n) * w091031 (m × n) N = K at c w020316
    have k : ∀ i j, |z i j| ≤ B ∧ |(a - z) i j| ≤ B := fun i j => by
      have h1 := abs_le.1 (w020316 i j)
      rw [show ((2⁻¹ : ℝ) • w343542 (w973183 ℚ a)) i j = 2⁻¹ * (a i j : ℝ) by simp [w343542]] at h1
      have h2 : a i j - 2 * z i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.2] : (a i j : ℝ) - 2 * z i j ≤ 2 * K)
      have h3 : 2 * z i j - a i j ≤ 2 * K := by exact_mod_cast (by linarith [h1.1] : 2 * (z i j : ℝ) - a i j ≤ 2 * K)
      have h4 := abs_le.1 (hB i j)
      rw [Matrix.sub_apply, abs_le, abs_le]
      omega
    rw [← add_sub_cancel z a]
    exact add_mem (ih z w617143 fun i j => (k i j).1)
      (ih _ (Set.mem_of_eq_of_mem ((w308319 ℚ).map_sub a z) (U.sub_mem ha w617143)) fun i j => (k i j).2)
def v734540 (o : w570889 r) : w599178 r ℚ →ₗ[ℚ] ℚ where
  toFun S := v821038 o ⬝ᵥ S *ᵥ v821038 o
  map_add' a b := by simp [add_mulVec]
  map_smul' c a := by simp [smul_mulVec]
theorem w582264 (o : w570889 r) : w341306 1 (v734540 o) := w534772.2 fun i j => by
  have e : v734540 o (single i j 1) = v821038 o i * v821038 o j := by
    change v821038 o ⬝ᵥ single i j 1 *ᵥ v821038 o = _
    rw [single_mulVec, one_mul]; exact dotProduct_single _ _ _
  have v : ∀ j, v821038 o j = 0 ∨ v821038 o j = 1 := fun j => by
    rcases o with _ | p
    · exact .inl rfl
    · simp only [v821038, Option.elim_some]; split_ifs <;> simp
  rw [of_apply, e]
  rcases v i with a | a <;> rcases v j with b | b <;> rw [a, b]
  exacts [⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
theorem w113909 (r : ℕ) : Fintype.card (w642562.w892880 r) ≤ r * r := (Fintype.card_subtype_le _).trans (by simp)
theorem w442198 (r : ℕ) : Fintype.card (w570889 r) ≤ r * r + 1 := by
  rw [Fintype.card_option]; exact Nat.add_le_add_right (w113909 r) 1
theorem w702829 {𝔲 : Sub r} {R : ℕ} (hB : w524132 R) (hr : r ≤ R) (h : w591806 𝔲 R) : ∃ (K : ℕ) (t : Set (w570889 r → ℤ)),
    K ≤ E 2 R ∧ (∀ a ∈ t, ∀ o, (a o).natAbs ≤ K) ∧
      ∀ a, a ∈ AddSubgroup.closure t ↔ ∀ v ∈ C.w354531 𝔲, ∑ o, (a o : ℚ) * v o = 0 := by
  let lv : (w570889 r → ℚ) → Matrix Unit (w570889 r) ℚ →ₗ[ℚ] ℚ := fun v => ∑ o, v o • entryLinearMap ℚ ℚ () o
  have e : ∀ v x, lv v x = ∑ o, x () o * v o := fun v x => by
    simp only [lv, LinearMap.sum_apply, LinearMap.smul_apply, entryLinearMap_apply, smul_eq_mul, mul_comm]
  let U : Submodule ℚ (Matrix Unit (w570889 r) ℚ) := ⨅ v ∈ C.w354531 𝔲, LinearMap.ker (lv v)
  have hU : ∀ x, x ∈ U ↔ ∀ v ∈ C.w354531 𝔲, ∑ o, x () o * v o = 0 := fun x => by
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker, e]
  have q : w273579 U (Fintype.card (Fin r × Fin r) * (1 * R) + 1) := ⟨lv '' {v ∈ C.w354531 𝔲 | ∀ o, ∃ z : ℤ,
      |z| ≤ (Fintype.card (Fin r × Fin r) * (1 * R) + 1 : ℕ) ∧ (z : ℚ) = v o}, by
      rintro _ ⟨v, w573381, rfl⟩
      refine w534772.2 fun i o => (w573381.2 o).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
      rw [of_apply, e]; simp [single], fun x => (hU x).trans ⟨by
      rintro hx _ ⟨v, w573381, rfl⟩
      exact (e v x).trans (hx v w573381.1), by
      rintro hx _ (rfl | ⟨S, hS, rfl⟩)
      · exact (e _ x).symm.trans (hx _ ⟨1, ⟨.inl rfl, fun o => ⟨1, by rw [abs_one]; omega, Int.cast_one⟩⟩, rfl⟩)
      · have f : ∀ S, (∑ o, x () o • v734540 o) S = ∑ o, x () o * C.w729349 S o := fun S => by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rfl
        have := push (s := {0}) h (∑ o, x () o • v734540 o) (fun B b m => (f _).trans ((e _ x).symm.trans (hx _
          ⟨_, ⟨.inr ⟨_, m, rfl⟩, fun o => ((w582264 o).val ⟨B, b, rfl⟩).imp fun z hz =>
            ⟨hz.1.trans (Nat.cast_le.2 (Nat.le_succ _)), hz.2⟩⟩, rfl⟩))) S hS
        rwa [Submodule.span_zero_singleton, Submodule.mem_bot, f] at this⟩⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * (Fintype.card (Unit × w570889 r) * w091031 (Unit × w570889 r) (w091031 (Unit × w570889 r)
    (Fintype.card (Fin r × Fin r) * (1 * R) + 1))) := ⟨_, rfl⟩
  refine ⟨K, {a | (∀ v ∈ C.w354531 𝔲, ∑ o, (a o : ℚ) * v o = 0) ∧ ∀ o, (a o).natAbs ≤ K}, ?_, fun a h => h.2,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · have h1 : Fintype.card (Unit × w570889 r) ≤ E 1 R := by
      rw [Fintype.card_prod, Fintype.card_unit, one_mul]
      exact (w442198 r).trans (w299695.w938564 hB (((Le.v570375 hr).mul (Le.v570375 hr)).add Le.v952775))
    have h2 := (w141596 hB (Nat.zero_le R) hr le_rfl).2.2.2.1
    rw [hK]
    exact w299695.v791119 hB (Le.mono (Le.mul Le.v952775 (Le.mul (Le.v570375 h1) (((w697355 _ _ h1).mono (j := 10)).val
      ((w697355 _ _ h1).val (((Le.v570375 h2).mul (Le.mul Le.v952775 (Le.v570375 (w299695.w633640 1 R)))).add Le.v952775))))))
  · exact (hU _).1 ((AddSubgroup.closure_le (U.toAddSubgroup.comap ((w308319 ℚ).toAddMonoidHom.comp
      (Pi.constAddMonoidHom Unit (w570889 r → ℤ))))).2 (fun a h => (hU _).2 h.1) ha)
  · exact AddSubgroup.mem_closure.2 fun H hH => w191975 (w191347 q)
      (H.comap (Pi.evalAddMonoidHom (fun _ : Unit => w570889 r → ℤ) ())) (fun z w617143 w020316 => hH (a := z ()) ⟨(hU _).1 w617143, fun o => by
        have := w020316 () o
        rw [← hK, ← Int.natCast_natAbs] at this
        exact Nat.cast_le.1 this⟩) (of fun _ => a) ((hU _).2 ha)
theorem w353429 {𝔲 : Sub r} {R : ℕ} (hB : w524132 R) (hr : r ≤ R) (h : w591806 𝔲 R) {s : Finset (w642562.w892880 r)}
    (hs : Function.Injective fun (S : 𝔲) (m : s) => w642562.w693447 S.1 m.1) (e : 𝔲) (m : s) (h1 : w642562.w693447 e.1 m.1 = 1)
    (h0 : ∀ m' : s, m' ≠ m → w642562.w693447 e.1 m'.1 = 0) (m' : w642562.w892880 r) : (w642562.w693447 e.1 m').den ≤ E 2 R := by
  let W : Sub r := ⨅ a : {a : s // a ≠ m}, LinearMap.ker (v734540 (some a.1.1))
  have q : w273579 W 1 := ⟨Set.range fun a : {a : s // a ≠ m} => v734540 (some a.1.1), by rintro _ ⟨a, rfl⟩; exact w582264 _,
    fun x => by simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Set.forall_mem_range]⟩
  have sp := w191347 ((w540013 h).v467638 q)
  obtain ⟨x, x1, w838305, w862646⟩ : ∃ x ∈ 𝔲 ⊓ W, w378386 (w091031 (Fin r × Fin r) (w091031 (Fin r × Fin r) R + 1)) x ∧ v734540 (some m.1) x ≠ 0 := by
    by_contra! c
    have := push (s := {0}) sp (v734540 (some m.1)) (fun B b mm => c _ mm ⟨B, b, rfl⟩) e.1
      ⟨e.2, (Submodule.mem_iInf _).2 fun a => h0 a.1 a.2⟩
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at this
    exact one_ne_zero (h1.symm.trans this)
  obtain ⟨z, w617143, w020316⟩ := (w582264 (some m.1)).val w838305
  obtain ⟨w, -, w187560⟩ := (w582264 (some m')).val w838305
  have ex : (⟨x, x1.1⟩ : 𝔲) = (z : ℚ) • e := hs (funext fun a => by
    change v734540 (some a.1) x = v734540 (some a.1) ((z : ℚ) • e.1)
    rw [map_smul, smul_eq_mul]
    by_cases c : a = m
    · rw [c, ← w020316, show v734540 (some m.1) e.1 = 1 from h1, mul_one]
    · rw [show v734540 (some a.1) e.1 = 0 from h0 a c, mul_zero]; exact (Submodule.mem_iInf _).1 x1.2 ⟨a, c⟩)
  rw [← w020316] at w862646
  have e2 : w642562.w693447 e.1 m' = Rat.divInt w z := by
    rw [Rat.divInt_eq_div, eq_div_iff w862646, w187560, show x = (z : ℚ) • e.1 from congrArg Subtype.val ex, map_smul, mul_comm]
    rfl
  have h2 := (w141596 hB (Nat.zero_le R) hr le_rfl).2.2.2.1
  rw [← Int.natCast_natAbs] at w617143
  rw [e2]
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 (Int.cast_ne_zero.1 w862646)) (Int.natCast_dvd.1 (Rat.den_dvd w z))).trans
    ((Nat.cast_le.1 w617143).trans (w299695.v791119 hB (Le.mono ((Le.v570375 h2).mul (Le.mul Le.v952775 (((w697355 _ _ h2).mono (j := 11)).val
      (((w697355 _ _ h2).val (Le.v570375 (w299695.w633640 1 R))).add Le.v952775)))))))
theorem w677788 (G : w486896) (l : w326116) {M R : ℕ} {𝔲 : Sub r} (D : v974137 g r M 𝔲) (hB : w524132 R) (hg : g ≤ R) (hr : r ≤ R) :
    D.w632472 (w982834 g r) (E 9 R) := by
  obtain ⟨𝔭, T, a, e, p⟩ := C.w870592 G l (g := g) (r := r)
  obtain ⟨f, pf, hf⟩ := w729243 l.w057649 _ (w141596 hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) fun A => ⟨a.2.1 A, p A⟩
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  refine ⟨𝔭, T, a, w684163 (w799569 this (w299695.up (w299695.v791119 hB (pf.val Le.v952775).mono))), ?_⟩
  rw [e]
  refine Set.Subset.antisymm (fun _ h => w884074 _ h) ?_
  rintro _ ⟨γ, h, T', h', rfl⟩
  exact w893910 G l (w822929 l h) h'
end w228282.w556393

namespace w228282.C
open Matrix Complex w810138 Filter Topology MvPolynomial
open Finsupp (degree mapDomain linearCombination)
open w299695 (Le)
theorem w348758 (G : w486896) (l : w326116) (w747348 : w971503) (w841755 : w701186) (cl : w473844) : w056784.w494990 := by
  intro g M c₁ 𝒯 hg r 𝔲 R hB hg' hr hM w419095 sp
  obtain ⟨K, t, hK', hK, hφ⟩ := w556393.w702829 hB hr sp
  classical
  have b := w841755 g r M c₁ 𝒯 hg
  obtain ⟨𝔭, T₀, a₀, e₀, -⟩ := w870592 G l (g := g) (r := r)
  have im := (cl g r M c₁ 𝒯 hg 𝔭 T₀ a₀).2.2.2
  rw [e₀] at im
  let A : Set (w247873 g r M →₀ ℕ) := {β | ∀ v ∈ w354531 𝔲, wt v β = ∑ o, ((K + 1 : ℕ) : ℚ) * v o}
  have dA : ∀ β ∈ A, degree β = Fintype.card (w570889 r) * (K + 1) := fun β h => by
    have := h 1 (.inl rfl)
    simp only [w667225, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact_mod_cast this
  have w314287 : 0 < Fintype.card (w570889 r) * (K + 1) := Nat.mul_pos Fintype.card_pos K.succ_pos
  have w966260 : Fintype.card (w570889 r) * (K + 1) ≤ w299695.E 3 R := w299695.v791119 hB (Le.mul (Le.v558824 (w556393.w442198 r)
    (((Le.v570375 (w299695.w718892 2 hr)).mul (Le.v570375 (w299695.w718892 2 hr))).add Le.v952775)) ((Le.v570375 hK').add Le.v952775))
  generalize Fintype.card (w570889 r) * (K + 1) = N at dA w314287 w966260
  have := ((Finsupp.finite_of_degree_le N).subset fun β h => (dA β h).le).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  have n1 : n ≤ w299695.E 4 R := by
    have := Fintype.card_le_of_injective (fun (i : Fin n) (k : w247873 g r M) => (⟨(e.symm i).1 k,
      Nat.lt_succ_of_le ((Finsupp.le_degree k _).trans (dA _ (e.symm i).2).le)⟩ : Fin (N + 1))) fun i j h =>
        e.symm.injective (Subtype.ext (Finsupp.ext fun k => Fin.mk.inj (congrFun h k)))
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin] at this
    exact this.trans (w299695.v791119 hB (((Le.v570375 w966260).add Le.v952775).pow (Le.v570375 (w299695.up (w056784.R.w286677 hB hg' hr hM)))))
  obtain ⟨α, hα, w899098⟩ : ∃ α : Fin n → w247873 g r M →₀ ℕ, (∀ i, α i ∈ A) ∧ ∀ β ∈ A, ∃ i, α i = β :=
    ⟨fun i => e.symm i, fun i => (e.symm i).2, fun β h => ⟨e ⟨β, h⟩, by simp⟩⟩
  have dg := fun i => dA _ (hα i)
  have hom : ∀ i i', w843587 𝔲 (α i) (α i') := fun i i' => w700094.2 fun v h => (hα i v h).trans (hα i' v h).symm
  have up : ∀ o : w570889 r, Function.update (fun _ => K + 1) o K + Pi.single o 1 = fun _ => K + 1 := fun o =>
    funext fun o' => by by_cases h : o' = o <;> simp [h]
  choose i₀ h₀ using fun c => w899098 (v504839 c fun _ => K + 1) fun v _ => by rw [w547725, w129484]
  choose ι hι using fun c (k : w247873 g r M) => w899098 (v504839 c (Function.update (fun _ => K + 1) k.1 K) + Finsupp.single k 1)
    fun v _ => by rw [w547725, map_add, w129484, w749801, up]
  choose w530770 hp using fun c i => w899098 (v504839 c (w236842 (α i))) fun v h => by rw [← hα i v h, w547725, w129484, w547725]
  have w463762 : ∀ c β, β + degree β • α (i₀ c) = v504839 c (w236842 β) + linearCombination ℕ α (mapDomain (ι c) β) := fun c β => by
    induction β using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, map_add, add_nsmul, add_add_add_comm, h, h',
        add_add_add_comm]
    | single k m =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, hι, h₀, Finsupp.degree_single, w749801, w854069]
      conv_lhs => rw [← up k.1]
      simp only [map_add, w854069, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
      abel
  have lam : ∀ c, ∀ a ∈ AddSubgroup.closure (t : Set (w570889 r → ℤ)), ∃ (m : ℕ) (d : w570889 r → ℕ) (z : Fin n →₀ ℕ),
      (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ v504839 c d = linearCombination ℕ α z := fun c a h => by
    have one : ∀ a ∈ AddSubgroup.closure (t : Set (w570889 r → ℤ)), (∀ o, (a o).natAbs ≤ K) → ∃ (m : ℕ) (d : w570889 r → ℕ)
        (z : Fin n →₀ ℕ), (∀ o, (d o : ℤ) = m * (K + 1) + a o) ∧ v504839 c d = linearCombination ℕ α z := fun a h h' => by
      have e : ∀ o, ((K + 1 + a o).toNat : ℤ) = K + 1 + a o := fun o => by have := h' o; omega
      obtain ⟨i, hi⟩ := w899098 (v504839 c fun o => (K + 1 + a o).toNat) fun v w573381 => by
        rw [w547725, w129484, ← add_zero (∑ o, ((K + 1 : ℕ) : ℚ) * v o), ← (hφ a).1 h v w573381, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ => by rw [← Int.cast_natCast, e]; push_cast; ring
      exact ⟨1, fun o => (K + 1 + a o).toNat, Finsupp.single i 1, fun o => by rw [e]; simp, by simp [hi]⟩
    refine AddSubgroup.closure_induction'' (fun a h => ?_) (fun a h => ?_) ?_ (fun a a' _ _ h h' => ?_) h
    · exact one a (AddSubgroup.subset_closure h) (hK a h)
    · exact one _ (neg_mem (AddSubgroup.subset_closure h)) fun o => by simpa using hK a h o
    · exact ⟨0, 0, 0, by simp, by simp⟩
    · obtain ⟨m, d, z, h1, h2⟩ := h
      obtain ⟨m', d', z', w860464, h2'⟩ := h'
      exact ⟨m + m', d + d', z + z', fun o => by
        rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, h1, w860464]; push_cast; ring, by rw [map_add, map_add, h2, h2']⟩
  have w469138 : ∀ {x : w247873 g r M → ℂ} {c}, (∀ o, x (o, c o) ≠ 0) → ∀ d, w097175 x (v504839 c d) ≠ 0 := fun h d => by
    rw [w099328]; exact Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)
  have gen : ∀ T ∈ w982834 g r, ∀ s : Finset (w247873 g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, w843587 𝔲 β β') →
      ∃ (γ : w247873 g r M →₀ ℕ) (e : ℕ), (∀ k ∈ γ.support, co M T k ≠ 0) ∧
        ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ l, α (j l) := fun T hT s hs => by
    choose c hc using (b.off T hT).2
    rcases s.eq_empty_or_nonempty with rfl | ⟨β₀, hβ₀⟩
    · exact ⟨0, 0, by simp, by simp⟩
    obtain ⟨n₀, d₀, hd⟩ : ∃ (n₀ : ℕ) (d₀ : w570889 r → ℕ), ∀ o, w236842 β₀ o + d₀ o = n₀ * (K + 1) :=
      ⟨Finset.univ.sup (w236842 β₀), fun o => _ - w236842 β₀ o, fun o => Nat.add_sub_cancel'
        ((Finset.le_sup (Finset.mem_univ o)).trans (Nat.le_mul_of_pos_right _ K.succ_pos))⟩
    have : ∀ β ∈ s, ∀ᶠ m : ℕ in atTop, ∃ z, β + (v504839 c d₀ + m • α (i₀ c)) = linearCombination ℕ α z := fun β hβ => by
      obtain ⟨m, d, z, h1, h2⟩ := lam c (fun o => (w236842 β o : ℤ) - w236842 β₀ o) ((hφ _).2 fun v w573381 => by
        have := w700094.1 (hs β hβ β₀ hβ₀) v w573381
        rw [w547725, w547725, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
        simpa only [Int.cast_sub, Int.cast_natCast, sub_mul] using this)
      refine (eventually_ge_atTop (degree β + m)).mono fun m' h => ?_
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨mapDomain (ι c) β + z + Finsupp.single (i₀ c) (n₀ + m''), ?_⟩
      have : v504839 c (w236842 β) + v504839 c d₀ + m • α (i₀ c) = v504839 c d + n₀ • α (i₀ c) := by
        rw [h₀, ← map_nsmul, ← map_nsmul, ← map_add, ← map_add, ← map_add]
        refine congrArg _ (funext fun o => ?_)
        have := hd o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        zify at this ⊢
        linear_combination this - h1 o
      rw [map_add, map_add, Finsupp.linearCombination_single, ← h2, add_nsmul, add_nsmul, add_nsmul]
      calc _ = β + degree β • α (i₀ c) + v504839 c d₀ + m • α (i₀ c) + m'' • α (i₀ c) := by abel
        _ = v504839 c (w236842 β) + v504839 c d₀ + m • α (i₀ c) + linearCombination ℕ α (mapDomain (ι c) β) + m'' • α (i₀ c) := by
          rw [w463762]; abel
        _ = _ := by rw [this]; abel
    obtain ⟨m, hm⟩ := ((eventually_all_finset s).2 this).exists
    obtain ⟨z₀, e₀⟩ := hm β₀ hβ₀
    refine ⟨v504839 c d₀ + m • α (i₀ c), degree z₀, w646339.1 (by
      rw [w127881, w571072, h₀]; exact mul_ne_zero (w469138 hc _) (pow_ne_zero _ (w469138 hc _))), fun β hβ => ?_⟩
    obtain ⟨z, e⟩ := hm β hβ
    rw [e]
    refine rep z _ (Nat.eq_of_mul_eq_mul_right w314287 ?_)
    rw [← w707902 dg, ← w707902 dg, ← e, ← e₀, map_add, map_add _ β₀, (hs β hβ β₀ hβ₀).1]
  refine ⟨⟨n, α, Finset.univ.filter fun V => ∃ U ∈ 𝒯, ∃ c : w570889 r → w529675 g M, ∀ i, (∀ x : w247873 g r M → ℂ,
    (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → w097175 x (α i) ≠ 0) → i ∈ V, w419095,
    ⟨fun T hT e => ?_, fun T hT => ?_, fun y _ ⟨V, hV, w328124⟩ hy => ?_⟩, fun T hT T' hT' => ⟨fun ⟨ρ, w873201, hρ⟩ => ?_, ?_⟩,
    fun π i => w899098 _ fun v h => ?_, hom, gen⟩, n1, fun i => (dg i).trans_le (w299695.up w966260)⟩
  · choose c hc using (b.off T hT).2
    exact w469138 hc (fun _ => K + 1) (by rw [← h₀]; exact congrFun e (i₀ c))
  · obtain ⟨⟨U, hU, h⟩, h'⟩ := b.off T hT
    choose c hc using h'
    exact ⟨Finset.univ.filter fun i => w097175 (co M T) (α i) ≠ 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, U, hU, c,
      fun i a => Finset.mem_filter.2 ⟨Finset.mem_univ _, a _ (Finset.prod_ne_zero_iff.1 h) hc⟩⟩,
      Finset.prod_ne_zero_iff.2 fun i h => (Finset.mem_filter.1 h).2⟩
  · obtain ⟨U, hU, c, hc⟩ := (Finset.mem_filter.1 hV).2
    replace hc := fun i h => Finset.prod_ne_zero_iff.1 w328124 i (hc i h)
    have w721243 : ∀ z z', linearCombination ℕ α z = linearCombination ℕ α z' → w097175 y z = w097175 y z' := fun z z' e => by
      have := hy (degree z) (monomial z 1 - monomial z' 1) ((isHomogeneous_monomial _ rfl).sub (isHomogeneous_monomial _
        (Nat.eq_of_mul_eq_mul_right w314287 (by rw [← w707902 dg, ← w707902 dg, e])))) fun T _ => by
          rw [map_sub, w678438, w678438, w388114, w388114, e, sub_self]
      rwa [map_sub, w678438, w678438, one_mul, one_mul, sub_eq_zero] at this
    obtain ⟨w, hw, w784294⟩ := w108307 (Set.range fun o i => (w236842 (α i) o : ℚ)) (fun i => y (w530770 c i))
      (fun i => hc _ fun x _ h => hp c i ▸ w469138 h _) fun p q h => by
        have := w721243 (∑ i, Finsupp.single (w530770 c i) (p i)) (∑ i, Finsupp.single (w530770 c i) (q i)) (by
          simp only [map_sum, Finsupp.linearCombination_single, hp, ← map_nsmul (v504839 c)]
          rw [← map_sum, ← map_sum]
          refine congrArg _ (funext fun o => ?_)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact_mod_cast h (fun i => (w236842 (α i) o : ℚ)) ⟨o, rfl⟩)
        simpa only [w017025, w096916] using this
    rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨τ, rfl⟩ := hw
    have w253539 : y (i₀ c) ≠ 0 := hc _ fun x _ h => h₀ c ▸ w469138 h _
    have w223984 : ∀ k, (∀ x : w247873 g r M → ℂ, (∀ u ∈ U, x (none, u) ≠ 0) → (∀ o, x (o, c o) ≠ 0) → x k ≠ 0) →
        ex (τ k.1) * y (ι c k) ≠ 0 := fun k h => mul_ne_zero (w714227 _) (hc _ fun x a a' => by
      rw [hι, w127881, w096916, pow_one]; exact mul_ne_zero (w469138 a' _) (h x a a'))
    obtain ⟨T, hT, par⟩ := im (fun k => ex (τ k.1) * y (ι c k)) ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun u h =>
      w223984 _ fun x a _ => a u h⟩, fun o => ⟨c o, w223984 _ fun x _ a => a o⟩⟩ fun m P hP h => by
        have := hy _ (X (i₀ c) * bind₁ (fun k => C (ex (τ k.1)) * X (ι c k)) P) ((isHomogeneous_X _ _).mul
          (hP.aeval _ fun k => isHomogeneous_C_mul_X _ _)) fun T hT => by
            rw [map_mul, eval_X, w979088]
            refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
            have : ∀ o, co M T (o, c o) ≠ 0 := fun o z => n0 (by
              change w097175 _ _ = 0
              rw [h₀, w099328]
              exact Finset.prod_eq_zero (Finset.mem_univ o) (by rw [z, zero_pow K.succ_ne_zero]))
            obtain ⟨T', hT', s, e⟩ := v563462 (M := M) l w747348 hT fun o => mul_ne_zero (w714227 (τ o))
              (w469138 this (Function.update (fun _ => K + 1) o K))
            rw [← mul_eq_zero_of_right (s ^ m) (h T' hT'), ← w145791 hP, ← e]
            congr 2
            funext k
            rw [map_mul, eval_C, eval_X, mul_assoc]
            exact congrArg _ (by change w097175 _ _ = _; rw [hι, w127881, w096916, pow_one])
        rw [map_mul, eval_X, w979088] at this
        simpa only [map_mul, eval_C, eval_X] using (mul_eq_zero.1 this).resolve_left w253539
    refine ⟨T, hT, w864450 (w225183 dg par) (w203803 ⟨y (i₀ c) ^ N, pow_ne_zero _ w253539, funext fun i => ?_⟩)⟩
    have := w721243 (Finsupp.single i 1 + Finsupp.single (i₀ c) N) (Finsupp.single (w530770 c i) 1 + mapDomain (ι c) (α i)) (by
      simp only [map_add, Finsupp.linearCombination_single, one_smul, hp, ← w463762, dg])
    simp only [w127881, w096916, pow_one, w154265] at this
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, this, w784294]
    refine (w568339 _ _ _).trans ?_
    rw [w400220, w547725]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp, Rat.cast_natCast, mul_comm (τ _)]
  · have cr : ∀ β β', w843587 𝔲 β β' → w097175 (co M T') β * w097175 (co M T) β' = w097175 (co M T') β' * w097175 (co M T) β := fun β β' h => by
      obtain ⟨γ, e, j, j', n0, k⟩ := w917188 (gen T' hT') h
      have s : ∀ j : Fin e → Fin n, ∏ i, v454453 α (co M T') (j i) = ρ ^ e * ∏ i, v454453 α (co M T) (j i) := fun j => by
        simp [hρ, Finset.prod_mul_distrib]
      refine mul_right_cancel₀ n0 ?_
      rw [mul_right_comm, (k _).1, mul_right_comm _ (w097175 (co M T) β), (k _).2, s, s, ← (k _).1, ← (k _).2]
      ring
    choose c hc using (b.off T hT).2
    have e1 : ∀ k, co M T' k = co M T' (k.1, c k.1) / co M T (k.1, c k.1) * co M T k := fun k => by
      rw [div_mul_eq_mul_div, eq_div_iff (hc _)]
      simpa using cr (Finsupp.single k 1) (Finsupp.single (k.1, c k.1) 1) (w837230 (by simp))
    obtain ⟨w, hw, w784294⟩ := w108307 (w354531 𝔲) (fun o => co M T' (o, c o) / co M T (o, c o))
      (fun o => let ⟨u, h⟩ := (b.off T' hT').2 o; left_ne_zero_of_mul ((e1 (o, u)).symm.trans_ne h)) fun p q h => by
        simp only [div_pow, Finset.prod_div_distrib, ← w099328]
        rw [div_eq_div_iff (w469138 hc _) (w469138 hc _)]
        exact cr _ _ (w700094.2 fun v w573381 => by rw [w547725, w547725, w129484, w129484, h v w573381])
    obtain ⟨a, S, m, e2⟩ := w041921 hw
    obtain ⟨m', w694113⟩ := w933235 l w747348 hT (w173464 w419095 m)
    obtain ⟨γ, hγ, e⟩ := b.sep _ m' T' hT' ⟨ex a, w714227 a, funext fun k => by
      rw [e1, Pi.smul_apply, w694113, w784294, e2, w958366, smul_eq_mul, mul_assoc]⟩
    exact ⟨γ, hγ, _, (w251867 l w419095 hT).ge ⟨S, m, rfl⟩, e⟩
  · rintro ⟨γ, hγ, T₁, h, rfl⟩
    refine w864450 ?_ (w225183 dg (((b.mem γ).1 hγ).2 T₁ h.1))
    obtain ⟨S, m, rfl⟩ := (w251867 l w419095 hT).le h
    choose c hc using (b.off T hT).2
    exact ⟨_, w714227 (v945348 (α (i₀ c)) S), funext fun i =>
      (w494767 l w747348 hT (w173464 w419095 m) (α i)).trans (by rw [w304352 (hom i (i₀ c)) m]; rfl)⟩
  · rw [← hα i v h]
    induction α i using Finsupp.induction_linear with
    | zero => simp
    | add a b h h' => rw [Finsupp.mapDomain_add, map_add, map_add, h, h']
    | single k e => simp
end w228282.C

namespace w228282.w642562
open Matrix Complex w810138 NumberField
open w299695 (Le)
variable {g r : ℕ}
theorem w645297 (l : w326116) : w056784.w335099 := by
  intro g r 𝔲 c sp
  have fix : ∀ γ : w467740 (g + r), w419489 γ → ∀ A ∈ v482476 g 𝔲, v886128 γ.1 * A * v886128 γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.w057649 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.w051665 g r).1 ℚ).1 _).1 ((l.w051665 g r).2.2.1 γ hγ).1
    have := (((l.w051665 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [w238469])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← w231131, mul_inv_cancel, show v886128 (1 : w467740 (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [w601501]
  obtain ⟨γ₀, h0, hc⟩ := w556393.w684163 (w556393.w455331 (g := g) l.w057649 sp)
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have w962180 := w798941 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (v482476 g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((v482476 g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (w962180 hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (w962180 hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : v482476 g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := v482476 g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
theorem w521496 (G : w486896) (l : w326116) (b : w920562) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))} (hg : w767388 g M c 𝒯)
    {𝔲 : Sub r} (D : v974137 g r M 𝔲) {R : ℕ} (hB : w299695.w524132 R) (hr : r ≤ R) (sp : w591806 𝔲 R) :
    ∃ n : ℕ, n ≤ w299695.E 3 R ∧ ∀ p ∈ w982834 g r, ∃ T ∈ w228282.v460018 (v482476 g 𝔲) p, w536022 M 𝔲 T ∧
      ∀ (k : w870640) [NumberField k], w642562.w882505 M ∈ k → (∀ i, w022064 (D.θ T) i ∈ k) →
        (∀ i, IsAlgebraic ℚ (w022064 (w228282.co M T) i)) ∧ (w773707 k (w022064 (w228282.co M T))).ncard ≤ n := by
  classical
  have hu : w886607 𝔲 := D.symm
  have w841755 := b.w860498 g r M c 𝒯 hg
  obtain ⟨s, hs⟩ := w477433 hu
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  have exp : ∀ S ∈ w821985 ℂ 𝔲, ∀ m', w443216 S (some m') = ∑ m : s, w443216 S (some m.1) * w693447 (e m).1 m' := fun S hS m' => by
    induction hS using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have lin : ∀ m', w693447 (∑ m : s, w693447 A m.1 • e m).1 m' = ∑ m : s, w693447 A m.1 * w693447 (e m).1 m' := fun m' => by
        simp [w693447, sum_mulVec, dotProduct_sum, smul_mulVec]
      have : (⟨A, hA⟩ : 𝔲) = ∑ m : s, w693447 A m.1 • e m := hs.1 (funext fun m => by
        simp only [lin, show ∀ a : s, w693447 (e a).1 m.1 = (Pi.single a 1 : s → ℚ) m from fun a => congrFun (he a) m]
        simp [Pi.single_apply])
      simp only [w349876]
      rw [← this] at lin
      exact_mod_cast lin m'
    | zero => simp [w443216]
    | add x y _ _ a b => simp only [w305826, add_mul, Finset.sum_add_distrib, ← a, ← b]
    | smul c x _ a => simp only [w633832, mul_assoc, ← Finset.mul_sum, ← a]
  let q : ℕ := ∏ x : s × w892880 r, (w693447 (e x.1).1 x.2).den
  have q0 : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  let Ω := Fintype.piFinset fun _ : w570889 r => Polynomial.nthRootsFinset q (1 : ℂ)
  have r2 : Le 1 (w299695.E 2 R) (r * r) := (Le.v570375 (w299695.w718892 2 hr)).mul (Le.v570375 (w299695.w718892 2 hr))
  have w087246 : Le 4 (w299695.E 2 R) q := Le.v558824 (Finset.prod_le_pow_card _ _ (w299695.E 2 R) fun x _ =>
    w556393.w353429 hB hr sp hs.1 (e x.1) x.1 ((congrFun (he x.1) x.1).trans (Pi.single_eq_same _ _))
      (fun a c => (congrFun (he x.1) a).trans (Pi.single_eq_of_ne c _)) x.2)
    ((Le.v570375 le_rfl).pow (Le.v558824 (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe]
      exact Nat.mul_le_mul ((Finset.card_le_univ s).trans (w556393.w113909 r)) (w556393.w113909 r)) (r2.mul r2)))
  refine ⟨Ω.card, w299695.v791119 hB (Le.v558824 ((Fintype.card_piFinset _).trans_le (Finset.prod_le_pow_card _ _ q fun _ _ =>
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots q 1)))
      (w087246.pow (Le.v558824 (w556393.w442198 r) (r2.add Le.v952775)).mono).mono), fun p hp => ?_⟩
  choose cc hc using (w841755.off p hp).2
  let t : s → ℂ := fun m => Complex.log (w228282.co M p (none, cc none) / w228282.co M p (some m.1, cc (some m.1))) / (Real.pi * I)
  let S : w300491 r := ∑ m : s, t m • (e m).1.map (Rat.cast : ℚ → ℂ)
  have hS : S ∈ w821985 ℂ 𝔲 := Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (e m).2, rfl⟩)
  have W : ∀ T ∈ w982834 g r, w228282.v460018 (v482476 g 𝔲) T = _ := fun T h => (((l.w556812 g r).2.2 T h).2.2.2.2.2 𝔲 hu).2.2.2
  have w377402 : p + v394629 g S ∈ w228282.v460018 (v482476 g 𝔲) p := W p hp ▸ ⟨S, hS, rfl⟩
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have w066308 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have n0 : w228282.co M (p + v394629 g S) (none, cc none) ≠ 0 := by
    rw [w811916 l b.hB1 M hu hp hS, w282966, x0, mul_one]; exact hc none
  have n1 : ∀ m ∈ s, w228282.co M (p + v394629 g S) (some m, cc (some m)) = w228282.co M (p + v394629 g S) (none, cc none) := fun m hm => by
    have : w443216 S (some m) = t ⟨m, hm⟩ := by
      have : w443216 S (some m) = ∑ a : s, t a * w443216 ((e a).1.map (Rat.cast : ℚ → ℂ)) (some m) := by
        simp [S, w443216, sum_mulVec, dotProduct_sum, smul_mulVec]
      simp only [this, w349876, show ∀ a : s, w693447 (e a).1 m = (Pi.single a 1 : s → ℚ) ⟨m, hm⟩ from fun a => congrFun (he a) ⟨m, hm⟩]
      simp [Pi.single_apply, apply_ite]
    rw [w811916 l b.hB1 M hu hp hS, w811916 l b.hB1 M hu hp hS, w282966, x0, mul_one, this, ex,
      show 2 * Real.pi * I * (t ⟨m, hm⟩ / 2) = t ⟨m, hm⟩ * (Real.pi * I) by ring, div_mul_cancel₀ _ w066308,
      Complex.exp_log (div_ne_zero (hc _) (hc _)), mul_div_cancel₀ _ (hc _)]
  refine ⟨_, w377402, ⟨s, cc, hs, n0, n1⟩, fun k _ hz hk => ?_⟩
  have hT := w377402.1
  generalize p + v394629 g S = T at n0 n1 hk hT ⊢
  have sub : w773707 k (w022064 (w228282.co M T)) ⊆ (fun ω : w570889 r → ℂ => w022064 fun i : w247873 g r M => w228282.co M T i * ω i.1) '' Ω := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨T', -, -, w391106⟩ := b.w094850 g r M hg.w441847.1 hg.w670872 σ (hσ _ (by rw [w810138.w882505, w020079 hg.w441847.1]; exact zpow_mem hz _)) T hT
    obtain ⟨γ, hγ, T₁, h1, e1⟩ := (D.sep T hT T' w391106.2.1).1 (w958780 (D.v164908 hT)
      ((w606481 (w481614 D w391106)).trans (funext fun i => hσ _ (hk i))))
    have e2 := w606481 w391106
    rw [e1, w175206 (((w841755.mem γ).1 hγ).2 T₁ h1.1)] at e2
    obtain ⟨S', hS', rfl⟩ := W T hT ▸ h1
    rw [funext (w811916 l b.hB1 M hu hT hS')] at e2
    refine ⟨fun o => ex (w443216 S' o / 2), Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => ?_), e2⟩
    rw [Polynomial.mem_nthRootsFinset q0]
    rcases o with _ | m'
    · rw [w282966, x0, one_pow]
    have : ∀ m : s, ∃ z : ℤ, q * (w443216 S' (some m.1) * w693447 (e m).1 m') = 2 * z := fun m => by
      have h := congrFun e2 ((some m.1, cc (some m.1)), (none, cc none))
      simp only [w022064, n1 _ m.2, w282966, x0, mul_one, div_self n0, map_one, mul_div_cancel_left₀ _ n0] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      obtain ⟨w, hw⟩ : (w693447 (e m).1 m').den ∣ q := Finset.dvd_prod_of_mem (fun x : s × w892880 r => (w693447 (e x.1).1 x.2).den)
        (Finset.mem_univ (m, m'))
      have a : w443216 S' (some m.1) = 2 * n := mul_left_cancel₀ w066308 (by linear_combination hn)
      have d : ((w693447 (e m).1 m' : ℚ) : ℂ) * (w693447 (e m).1 m').den = (w693447 (e m).1 m').num := by
        exact_mod_cast Rat.mul_den_eq_num (w693447 (e m).1 m')
      exact ⟨n * w * (w693447 (e m).1 m').num, by rw [a, hw]; push_cast; linear_combination 2 * n * w * d⟩
    choose z hz using this
    rw [ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨∑ m, z m, ?_⟩
    have : q * w443216 S' (some m') = 2 * ∑ m, (z m : ℂ) := by
      rw [exp S' hS', Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => hz m
    push_cast
    linear_combination Real.pi * I * this
  have fin := (Ω.finite_toSet.image _).subset sub
  refine ⟨fun i => ?_, (Set.ncard_le_ncard sub (Ω.finite_toSet.image _)).trans
    ((Set.ncard_image_le Ω.finite_toSet).trans_eq (Set.ncard_coe_finset _))⟩
  have : IsAlgebraic k (w022064 (w228282.co M T) i) := (G.f.w948529 k.toSubfield (w810138.w557246.w089290 _ fun a h => w810138.w557246.w351632 k h)).2.1 _
    ((fin.image fun x => x i).countable.mono (by rintro _ ⟨σ, h, rfl⟩; exact ⟨_, ⟨σ, h, rfl⟩, rfl⟩))
  exact this.restrictScalars ℚ
theorem w793138 (G : w486896) (l : w326116) (b : w920562) (w656176 : w056784.w638137) : w056784.w955659 := fun g M lv r 𝔲 D R w785716 p hp => by
  obtain ⟨hB, -, hr, -⟩ := w785716.1.w641148 lv
  obtain ⟨n, n1, h⟩ := w521496 G l b (w656176 g M lv).good D hB hr w785716.2.2.2
  obtain ⟨T, h1, h2, h3⟩ := h p hp
  exact ⟨T, h1, h2, fun k _ a b => ⟨(h3 k a b).1, (h3 k a b).2.trans (w299695.up n1)⟩⟩
end w228282.w642562
