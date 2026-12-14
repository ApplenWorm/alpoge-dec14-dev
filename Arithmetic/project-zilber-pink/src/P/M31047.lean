import P.M42813
import P.M31993
import P.M21248

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.C.w812906
open Matrix MvPolynomial w581521 w581521.w704916 K K.P w060607
open w933418 (v088177)
open Ideal.Quotient (mk)
attribute [local irreducible] w857491
variable {c : Sc} {s : v088177} {σ τ B U U' : Type} [Fintype σ] [Fintype τ] [CommRing B] [CommRing U] [CommRing U'] {R m : ℕ} {ρ : σ → B}
  {P : w544874 B s.N s.m} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {υ : τ → U} {φ : B →+* U} {J : Fin s.N → Fin s.N × Fin s.N}
  {S : Finset (w427199 s.N ℚ)}

variable (P φ) in
def w904459 (y : w249891 s → U) (z : Fin s.N → U) (Q : MvPolynomial (Fin s.N) ℤ) : U := eval z (w582664 (Int.castRingHom U) (w656176 y) Q - map φ (P.τ Q))
theorem w521173 (ψ : U →+* U') (y z Q) : ψ (w904459 P φ y z Q) = w904459 P (ψ.comp φ) (ψ ∘ y) (ψ ∘ z) Q := by
  rw [w904459, map_eval, map_sub, w882801, MvPolynomial.map_map]; rfl
theorem w703090 (y z Q) : w904459 P φ y z Q = aeval (w656176 y *ᵥ z) Q - ∑ e ∈ (P.τ Q).support, φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i := by
  rw [w904459, map_sub, eval_map, eval₂_eq' φ, w582664, eval₂_comp_left, aeval_def]
  congr 2
  · exact RingHom.ext_int _ _
  · ext i; simp [mulVec, dotProduct]
theorem w758552 (y : w249891 s → U) (i j) : w656176 y i j = y (some (i, j)) := rfl
theorem w249642 {V : ValuationSubring ℂ} {p : ℕ} (hp : p.Prime) (v : V.valuation p < 1) {M : ℤ} (h : ¬(p : ℤ) ∣ M) : IsUnit (M : V) := by
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 h).map (Int.castRingHom V)
  exact isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun u =>
    v.ne (by simpa using (V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right u)))
section
variable [r : w219439 c R 0] (w942729 : v721114 s.L R)
include r w942729
theorem v258725 : w219439 c s.N 0 := ⟨w942729.1.trans r.le⟩
theorem w912468 (i j k) : w219439 c (s.L.c i j k).natAbs 0 := ⟨(Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (w942729.2 i j k))).trans r.le⟩
variable [w219439 c (Fintype.card τ) 8] [w219439 c m 0]
theorem w361992 {g : w427199 s.N U} (h : ∀ i j, v080436 c υ (g i j) 9) :
    (∀ i j, v080436 c υ (w464112 J g i j) 15) ∧ v080436 c υ (w581521.w825663 s.L U).det 20 ∧ v080436 c υ (w498182 m J g) 25 := by
  have := v258725 (c := c) w942729
  have := w912468 (c := c) w942729
  have a (i j : Fin s.N) : v080436 c υ (w464112 J g i j) 15 := by rw [w464112, of_apply]; exact .v376620 15
  have b (i j : Fin s.N) : v080436 c υ (w581521.w825663 s.L U i j) 15 := by
    rw [show w581521.w825663 s.L U i j = ∑ p : Fin s.N × Fin s.N, (s.L.c i p.1 p.2 : U) * s.L.c j p.2 p.1 by
      simp [w581521.w825663, trace, mul_apply, Fintype.sum_prod_type]]
    exact .v376620 15
  exact ⟨a, .v376620 20, by rw [w498182]; exact .v376620 25⟩
variable (pd : w947586 R ρ P 𝒬) (hρ : ∀ i, v080436 c υ (φ (ρ i)) 8) {n z : Fin s.N → U} {y : w249891 s → U} (hy : ∀ j, v080436 c υ (y j) 8)
include pd hρ
omit w942729 in
theorem w447284 {a : B} (h : w901829 R ρ a) : v080436 c ρ a 8 ∧ v080436 c υ (φ a) 9 := by
  obtain ⟨f, p, rfl⟩ := h
  have := v080436.v115716 (c := c) (υ := ρ) (j := 8) (n := ⟨pd.1.1.trans (o097893 c R 8)⟩) p
  exact ⟨this, this.ev φ hρ⟩
include hy
theorem w474623 (hn : ∀ b, v080436 c υ (n b) 9) (i) : v080436 c υ (w228561 P m J φ n y i) 30 := by
  have := v258725 (c := c) w942729
  have := w912468 (c := c) w942729
  have := (w361992 (m := m) (J := J) (g := w656176 y) w942729 fun i j => (hy _).up).2.2
  have (i : Fin s.N) := (w447284 pd hρ (pd.2.2.1 i).1).2
  have (i j k : Fin s.N) := (w447284 pd hρ ((pd.2.2.1 i).2 j k)).2
  rcases i with _ | b | ⟨_ | i, p⟩
  · rw [w228561]; exact .v376620 30
  · rw [w228561]; exact .v376620 30
  all_goals
    simp only [w228561, Matrix.sub_apply, mul_apply, w656176, of_apply, w544874.ad, v654344, w581521.ad, w454723, diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, Function.comp]
    exact .v376620 30
theorem w233131 (hz : ∀ b, v080436 c υ (z b) 8) {Q} (q : Q ∈ 𝒬) (h : w117227 R Q) : v080436 c υ (w904459 P φ y z Q) 30 := by
  have := v258725 (c := c) w942729
  have : v080436 c υ (aeval (w656176 y *ᵥ z) Q) 13 := v080436.ev (.id U) (n := ⟨o097893 c _ 12⟩) (.v115716 (n := ⟨o097893 c _ 12⟩) h) fun t => by
    simp only [RingHom.id_apply, mulVec, dotProduct, w656176, of_apply]; exact .v376620 12
  have d := (pd.2.2.2 Q q).1.trans r.le
  have : w219439 c (P.τ Q).support.card 1 := ⟨(w919638 (o097893 c _ 0) d).trans (c.v512875 0 1)⟩
  have := v080436.v078602 (c := c) (υ := υ) (t := (P.τ Q).support) (f := fun e => φ ((P.τ Q).coeff e) * ∏ i, z i ^ e i) fun e u => by
    have := (w447284 pd hρ ((pd.2.2.2 Q q).2 e)).2
    have (i : Fin s.N) : w219439 c (e i) 0 := ⟨(monomial_le_degreeOf i u).trans ((degreeOf_le_totalDegree _ i).trans d)⟩
    exact .v376620 20
  rw [w703090]
  exact .v376620 30
theorem w175443 (h : w228561 P m J φ n y = 0) {d : Derivation ℤ U U} (z : ∀ b, d (n b) = 0) {b a} (hd : ∀ j, d (φ (P.t j)) = if b = j then 1 else 0)
    (cn : w915899 P φ (w656176 y) d a) : (∀ i, v080436 c υ (d (φ (ρ i))) 9) ∧ (∀ i, v080436 c υ (a i) 30) ∧ ∀ j, v080436 c υ (d (y j)) 50 := by
  have := v258725 (c := c) w942729
  have := w912468 (c := c) w942729
  have hg (i j : Fin s.N) : v080436 c υ (w656176 y i j) 9 := (hy _).up
  obtain ⟨_, _, -⟩ := w361992 (m := m) (J := J) w942729 hg
  have (i : Fin s.N) := (w447284 pd hρ (pd.2.2.1 i).1).2
  have (i j : Fin s.N) := (w447284 pd hρ (((pd.2.1 b).2.2 i).2 j)).2
  have e1 : P.v748064 φ d = (P.Γ b).map φ := by simp [w544874.v748064, hd]
  have d1 (i : σ) : v080436 c υ (d (φ (ρ i))) 9 := by
    rw [show d (φ (ρ i)) = φ (P.d b (ρ i)) by simp [cn.1 (ρ i), hd]]
    exact (w447284 pd hρ ((pd.2.1 b).2.1 i)).2
  have (i : Fin s.N) := v080436.w107538 φ (n := ⟨o097893 c _ 9⟩) (w447284 pd hρ (pd.2.2.1 i).1).1.up (fun t => (hρ t).up) d d1
  have u : y none * w498182 m J (w656176 y) = 1 := sub_eq_zero.1 (congrFun h none)
  have d2 (i : Fin s.N) : v080436 c υ (a i) 30 := by
    have e : a = (y none * (m * (2 * (w581521.w825663 s.L U).det) * (w656176 y).det)) • (w464112 J (w656176 y)).adjugate *ᵥ w464112 J (w656176 y) *ᵥ a := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul, mul_assoc, mul_assoc _ (w656176 y).det, ← w498182, u, one_smul]
    rw [e, w695119 (v458770 h) z cn, e1]
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_apply, Matrix.map_apply, Pi.sub_apply, Function.comp, w758552]
    exact .v376620 30
  have d3 (p : Fin s.N × Fin s.N) : v080436 c υ (d (y (some p))) 40 := by
    rw [show d (y (some p)) = (w581521.ad s.L U a * w656176 y) p.1 p.2 - (w656176 y * P.v748064 φ d) p.1 p.2 from
      congrFun₂ (eq_sub_of_add_eq cn.2) p.1 p.2, e1, w576178]
    simp only [mul_apply, Matrix.map_apply]
    exact .v376620 40
  refine ⟨d1, d2, Option.forall.2 ⟨?_, fun p => (d3 p).up⟩⟩
  have : w219439 c (Fintype.card (Fin s.N × Fin s.N)) 8 := ⟨o097893 c _ 8⟩
  have : v080436 c υ (d (w498182 m J (w656176 y))) 44 := v080436.w107538 (x := fun p => y (some p)) (.id U) (n := ⟨o097893 c _ 40⟩)
    (w361992 (g := w656176 y) w942729 fun i j => (v080436.v910903 (υ := fun p => y (some p)) (i, j)).up).2.2.up (fun t => (hy _).up) d d3
  rw [d.leibniz_of_mul_eq_one u, smul_eq_mul]
  exact .v376620 50
end
theorem w510255 {N : ℕ} (g : w524132 N) (l : R ≤ N) (w942729 : v721114 s.L R) (pd : w947586 R ρ P 𝒬) (ε : τ ≃ σ ⊕ w249891 s) {n : Fin s.N → ℕ} (hn : ∀ b, n b ≤ N) :
    w495851 (A 50 N) (Sum.elim (w609057 P N J (.id B) (Nat.cast ∘ n) ∘ ρ) (w597710 P N J (.id B) (Nat.cast ∘ n)) ∘ ε) := by
  classical
  have : w219439 (w975141 g) R 0 := ⟨l⟩
  have := v258725 (c := w975141 g) w942729
  have : w219439 (w975141 g) (Fintype.card σ) 0 := ⟨pd.1.1.trans l⟩
  have : w219439 (w975141 g) (Fintype.card τ) 8 := ⟨(Fintype.card_congr ε).trans_le (o097893 _ _ 8)⟩
  have (b : Fin s.N) : w219439 (w975141 g) (n b) 0 := ⟨hn b⟩
  have v (t) : v080436 (w975141 g) (Sum.elim (C ∘ ρ) X ∘ ε : _ → MvPolynomial (w249891 s) B) (Sum.elim (C ∘ ρ) X t) 8 := ε.apply_symm_apply t ▸ .v910903 _
  choose f f1 f2 using fun i => (w474623 (m := N) (J := J) (φ := C.comp (.id B)) (n := C ∘ Nat.cast ∘ n) (y := X) w942729 pd
    (fun i => v (.inl i)) (fun j => v (.inr j)) (fun b => by simp only [Function.comp, map_natCast]; exact .v376620 9) i).toC
  refine ⟨o097893 (w975141 g) _ 50, eq_top_iff.2 fun a _ => ?_, ?_⟩
  · rw [ε.surjective.range_comp]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction a using MvPolynomial.induction_on with
    | C a =>
      change w609057 P N J (.id B) (Nat.cast ∘ n) a ∈ _
      refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (pd.1.2.1.ge (Subring.mem_top a)))
      exact Set.range_subset_iff.2 fun i => Subring.subset_closure ⟨.inl i, rfl⟩
    | add p q u w => exact add_mem (u trivial) (w trivial)
    | mul_X p j u => exact mul_mem (u trivial) (Subring.subset_closure ⟨.inr j, rfl⟩)
  obtain ⟨Z, w512847⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have w685942 : w671894 (A 50 N) fun ξ : τ → ℂ => Z (ξ ∘ ε.symm ∘ .inl) ∧ ∀ i, eval ξ (f i) = 0 := by
    have := (w673381.v376620 (s := w975141 g) (w512847 ▸ pd.1.2.2 : w671894 R Z)).comp
    have := fun i => v921748.w130823 (s := w975141 g) (f1 i)
    exact w402775 (w975141 g) 50
  subst w512847
  convert w685942 using 2 with ξ
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨x.comp (w609057 ..), funext fun i => by simp⟩, fun i => Eq.trans ?_ ((f2 i (x.comp (mk _))).symm.trans
      ((congrArg x (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))).trans (map_zero x)))⟩
    exact congrArg (eval · (f i)) (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)
  · rintro ⟨⟨x, e⟩, h⟩
    have w : Sum.elim (x ∘ ρ) (ξ ∘ ε.symm ∘ .inr) ∘ ε = ξ := funext fun t => by
      rw [← e, ← Sum.comp_elim, ← Sum.comp_elim, Sum.elim_inl_inr]; simp
    generalize ξ ∘ ε.symm ∘ .inr = y at w
    have a : (eval₂Hom x y).comp C = x := RingHom.ext (eval₂Hom_C x y)
    have b : eval₂Hom x y ∘ X = y := funext (eval₂Hom_X' x y)
    obtain ⟨θ, rfl, rfl⟩ := v003294 (P := P) (m := N) (J := J) (φ := .id B) (n := Nat.cast ∘ n) (y := y) x (funext fun i => by
      have := (w576002 _ i).symm.trans (f2 i (eval₂Hom x y))
      rwa [← RingHom.comp_assoc, ← Function.comp_assoc, ← Function.comp_assoc _ _ ε, Sum.comp_elim, ← Function.comp_assoc _ _ ρ,
        ← RingHom.coe_comp, a, b, w, h] at this)
    exact ⟨θ, w.symm.trans (funext fun t => by simp only [Function.comp]; cases ε t <;> rfl)⟩
variable (g : w524132 R) (w942729 : v721114 s.L R) (hQ : ∀ Q ∈ 𝒬, w117227 R Q)
include g w942729 hQ
theorem nz (h : ∀ δ ∈ S, ∀ i j, w123946 R (δ i j)) {p : ℕ} (l : A 4 R < p) (k : Type) [Field k] [CharP k p] : w534867 𝒬 S k := fun δ d Q q e u => by
  have := v258725 (c := w975141 g) w942729
  have a : v071449 ((w975141 g).v836415 2) (map (Int.castRingHom ℚ) Q) := w172116 ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hQ Q q).1,
    fun m => by rw [coeff_map]; exact w511838 ((hQ Q q).2 m) (v224196 g)⟩ (o097893 _ R 2)
  have b := w419881.w789778 (w172116 (w012922 (f := δ.map C *ᵥ X) (o097893 _ _ 2) (o097893 _ _ 2) (v224196 ((w975141 g).w774495 2)) (fun t => w172116 (w530893 (o097893 _ _ 1)
    fun j _ => w172116 (w234773 (o097893 (w975141 g) _ 0) (w907492 (h δ d t j)) (w913296 (v224196 g) j) (v224196 g)) ((w975141 g).v512875 0 8)) ((w975141 g).v512875 1 4)) a)
    ((w975141 g).v512875 2 28)) (w172116 a (w975141 g).up) (v224196 ((w975141 g).w774495 3))
  rw [show bind₁ _ _ = _ from (w538306 δ Q).symm] at b
  have := ((v783589.w085240 _ _ (w174985 (Rat.castHom ℂ) ((w172116 b ((w975141 g).v512875 3 8)).2 e))).2.2.2.2.2.2 _ rfl).2
  exact Rat.num_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((CharP.intCast_eq_zero_iff k p _).1 u) (this.trans_lt (Int.ofNat_lt.2 l)))
variable (pd : w947586 R ρ P 𝒬)
include pd
theorem w692554 : ∃ Φ : (Fin s.N → Fin s.N × Fin s.N) → ((σ → ℂ) × (Fin s.N → ℂ)) × (w249891 s → ℂ) → Prop, (∀ J, w671894 (A 50 R) (Φ J)) ∧
    ∀ J ε n y, w897359 P J 𝒬 ε n y ↔ Φ J ((ε ∘ ρ, n), y) := by
  classical
  have := v258725 (c := w975141 g) w942729
  have : w219439 (w975141 g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have : w219439 (w975141 g) (Fintype.card (σ ⊕ Fin s.N ⊕ w249891 s ⊕ Fin s.N)) 8 := ⟨o097893 _ _ 8⟩
  have v := v080436.v910903 (c := w975141 g) (υ := (Sum.elim (C ∘ ρ) X : _ → MvPolynomial (Fin s.N ⊕ w249891 s ⊕ Fin s.N) B))
  choose f f1 f2 using fun J i => (w474623 (m := 1) (J := J) (φ := C) (n := X ∘ .inl) (y := X ∘ .inr ∘ .inl) w942729 pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => (v (.inr _)).up) i).toC
  choose e e1 e2 using fun Q : 𝒬 => (w233131 (φ := C) (z := X ∘ .inr ∘ .inr) (y := X ∘ .inr ∘ .inl) w942729 pd (fun i => v (.inl i))
    (fun j => v (.inr _)) (fun b => v (.inr _)) Q.2 (hQ _ Q.2)).toC
  refine ⟨fun J p => ∀ z, (∀ i, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (f J i) = 0) ∧
    ∀ Q, eval (Sum.elim p.1.1 (Sum.elim p.1.2 (Sum.elim p.2 z))) (e Q) = 0, fun J => ?_, fun J ε n y => ?_⟩
  · have := v783589.w303121.w975141 g
    have := fun i => v921748.w130823 (s := w975141 g) (f1 J i)
    have := fun Q => v921748.w130823 (s := w975141 g) (e1 Q)
    exact w946645 (w975141 g) 50
  have a (w : Fin s.N ⊕ w249891 s ⊕ Fin s.N → ℂ) : (eval₂Hom ε w).comp C = ε ∧ eval₂Hom ε w ∘ X = w ∧
      Sum.elim (ε ∘ ρ) w = eval₂Hom ε w ∘ Sum.elim (C ∘ ρ) X :=
    ⟨RingHom.ext (eval₂Hom_C ε w), funext (eval₂Hom_X' ε w), funext fun t => by cases t <;> simp⟩
  simp only [(a _).2.2, ← f2, ← e2, w576002, w521173, ← Function.comp_assoc, (a _).1, (a _).2.1]
  exact ⟨fun h z => ⟨congrFun h.1, fun Q => (congrArg (eval z) (sub_eq_zero.2 (h.2.2 Q Q.2))).trans (map_zero _)⟩,
    fun h => ⟨funext (h 0).1, (v458770 (funext (h 0).1)).1, fun Q q => sub_eq_zero.1 (MvPolynomial.funext fun z =>
      ((h z).2 ⟨Q, q⟩).trans (map_zero _).symm)⟩⟩
variable (w001567 : w660895) [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B] (hy : w947202 P 𝒬 S)
include w001567 hy
theorem w191389 : Ab (A 91 R) fun _ V => ∀ x : B →+* V, ∃ J, ∃ n : Fin s.N → ℕ, (∀ t, n t ≤ A 64 R) ∧ ∃ y, (∀ j, y j ∈ V) ∧
    w897359 P J 𝒬 (V.subtype.comp x) (Nat.cast ∘ n) y := by
  obtain ⟨Φ, f1, f2⟩ := w692554 g w942729 hQ pd
  have := v258725 (c := w975141 g) w942729
  have : w219439 (w975141 g) (Fintype.card σ) 0 := ⟨pd.1.1⟩
  have f1 J := w673381.v376620 (s := w975141 g) (R := (w975141 g).v836415 50) (f1 J)
  obtain ⟨M, M0, h⟩ := v738330 hy (G := {n | ∀ t, n t ≤ A 64 R}) fun ε => by
    obtain ⟨J, b, w277002, h⟩ := v434556 hy ε
    have := v783589.w303121.w975141 g
    have := (f1 J).comp
    simp only [f2] at h ⊢
    exact ⟨J, w623496 w001567 ((w975141 g).w774495 60) (o097893 _ _ 60) (o097893 _ _ 60) (S := fun p => ∃ y, Φ J (p, y)) (w946645 (w975141 g) 60) w277002 h⟩
  obtain ⟨Z, w512847⟩ : ∃ Z : (σ → ℂ) → Prop, Z = fun ξ => ∃ x : B →+* ℂ, ξ = x ∘ ρ := ⟨_, rfl⟩
  have w269440 : w497769 (A 90 R) fun V (_ : Unit) => ∀ ξ, Z ξ → (∀ i, ξ i ∈ V) → ∃ J, ∃ n : Fin s.N → Fin ((w975141 g).v836415 64 + 1), ∃ y, (∀ j, y j ∈ V) ∧
      Φ J ((ξ, fun t => (n t).1), y) := by
    have := v783589.w704239.w975141 g
    have := (w673381.v376620 (s := w975141 g) (w512847 ▸ pd.1.2.2 : w671894 R Z)).w321856.comp
    have := fun J => (f1 J).w321856.comp
    exact w269440 (w975141 g) 90
  subst w512847
  intro p hp l V v x
  obtain ⟨J, n, y, u, w⟩ := v783589.v863990 _ _ ((w975141 g).w774495 90) w269440 (fun b => by
    obtain ⟨p, l, hp⟩ := Nat.exists_infinite_primes (b + M.natAbs + 1)
    have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
    obtain ⟨V, v⟩ := Z.w891315.v485645 (Int.castRingHom ℂ).injective_int (Ideal.span {(p : ℤ)})
    have v : V.valuation p < 1 := by simpa using (v p).2.2 (Ideal.mem_span_singleton_self _)
    refine ⟨p, hp, by omega, V, v, ?_⟩
    rintro _ ⟨x, rfl⟩ u
    obtain ⟨J, n, hn, y, u, w⟩ := h V (x.codRestrict V fun a => (Subring.closure_le (t := V.toSubring.comap x)).2
      (Set.range_subset_iff.2 u) (pd.1.2.1.ge trivial)) (w249642 hp v fun d => by
        have := Nat.le_of_dvd (Int.natAbs_pos.2 M0) (Int.natCast_dvd.1 d); omega)
    exact ⟨J, fun t => ⟨n t, Nat.lt_succ_of_le (hn t)⟩, y, u, (f2 ..).1 w⟩) p hp (((w975141 g).up (j := 91)).trans_lt l) V v _ ⟨V.subtype.comp x, rfl⟩ fun i => (x _).2
  exact ⟨J, fun t => n t, fun t => Nat.le_of_lt_succ (n t).2, y, u, (f2 ..).2 w⟩
theorem v537254 (w109143 : w810138.F.w781405) (w337609 : w167885.w957932 (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t)) {N p : ℕ} (w314287 : 0 < N)
    (d : (A 91 R).factorial ∣ N) (hp : p.Prime) (u : ¬p ∣ N) (𝔪 : Ideal B) [𝔪.IsPrime] (h : (p : B) ∈ 𝔪) :
    ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : w427199 s.N U) (n : ℕ) (υ : Fin n → U) (q : Ideal U), w265173 s U ∧
      IsUnit (N : U) ∧ ι.Etale ∧ v463352 P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ w495851 (A 70 N) υ ∧ (∀ i, w901829 (A 70 N) υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → w915899 P ι g d a → (∀ i, w901829 (A 70 N) υ (d (υ i))) ∧ ∀ i, w901829 (A 70 N) υ (a i) := by
  obtain ⟨t, ht⟩ := (w109143 w810138.F.w340002 ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 s.m
  obtain ⟨ε, i⟩ := v602423 w337609 R.factorial_ne_zero (ht.restrictScalars (RingHom.injective_int _))
  obtain ⟨V, v⟩ := Z.w891315.v485645 i 𝔪
  have vp : V.valuation p < 1 := map_natCast ε p ▸ (v p).2.2 h
  have l := (Nat.self_le_factorial _).trans (Nat.le_of_dvd w314287 d)
  have l' := (w214441 91 R).trans l
  have g' : w524132 N := g.trans l'
  obtain ⟨J, n, hn, y, w223984, y2⟩ := w191389 g w942729 hQ pd w001567 hy p hp (lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)) V vp
    (ε.codRestrict V fun a => (v a).1)
  obtain ⟨e, η, e1, e2, w694113, w033666⟩ := comp (m := N) hy w337609 ((Nat.factorial_dvd_factorial (w214441 91 R)).trans d) _
    (Int.cast_natCast (R := V) N ▸ w249642 hp vp (mt Int.natCast_dvd_natCast.1 u)) w223984 y2
  let κ := (Fintype.equivFin (σ ⊕ w249891 s)).symm
  have w044465 := w773034 w001567 ((w975141 g').w774495 50) (w510255 (J := J) g' l' w942729 pd κ fun b => (hn b).trans (((w975141 g).up (j := 91)).trans l)) e1
  have q := w235824 (w641721 P N J (.id B) (Nat.cast ∘ n)) (algebraMap _ (Localization.Away e))
  have w := w440805 (v458770 q).2.2
  have : w219439 (w975141 g') R 0 := ⟨l'⟩
  have := v258725 (c := w975141 g') w942729
  have : w219439 (w975141 g') (Fintype.card σ) 0 := ⟨pd.1.1.trans l'⟩
  have : w219439 (w975141 g') (Fintype.card (Fin (Fintype.card (σ ⊕ w249891 s)))) 8 := ⟨o097893 _ _ 8⟩
  have a (t) : v080436 (w975141 g') (algebraMap _ (Localization.Away e) ∘ Sum.elim (w609057 P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (w597710 P N J (.id B) (Nat.cast ∘ n)) ∘ κ) (algebraMap _ _ (Sum.elim (w609057 P N J (.id B) (Nat.cast ∘ n) ∘ ρ)
      (w597710 P N J (.id B) (Nat.cast ∘ n)) t)) 8 := κ.apply_symm_apply t ▸ .v910903 _
  refine ⟨_, _, e2, _, _, _, _, (IsLocalRing.maximalIdeal V).comap η, w.2.1, w.1, w167885.R.w961045 (v508129 _ _ _ _ hy.ok)
    (RingHom.etale_algebraMap.2 (.of_isLocalizationAway e)), w033666, inferInstance, ?_, w044465, fun i => ((a (.inl i)).up (j := 69)).v602622,
    fun b d z o cn => ?_⟩
  · rw [Ideal.comap_comap, w694113]
    exact Ideal.ext fun b => (V.valuation_lt_one_iff _).trans (v b).2
  obtain ⟨d1, d2, d3⟩ := w175443 w942729 pd (fun i => a (.inl i)) (fun j => a (.inr j)) q (fun b => by simp) o cn
  refine ⟨fun i => v080436.v602622 (c := w975141 g') (j := 69) ?_, fun i => ((d2 i).up (j := 69)).v602622⟩
  obtain ⟨i | j, rfl⟩ := κ.symm.surjective i <;> simp only [Function.comp_apply (g := κ), Function.comp_apply (x := κ.symm _), κ.apply_symm_apply]
  exacts [(d1 i).up, (d3 j).up]
omit g w942729 hQ pd hy in
theorem w367446 (w109143 : w810138.F.w781405) {F : ℕ → ℕ} (w779923 : w265480 F) : w152561 (w733626 F) := fun R σ B _ _ _ _ ρ g w044465 s l H μ 𝒬 P sh ok pd ex w337609 N w314287 d => by
  classical
  have : Algebra.FiniteType ℤ B := ⟨⟨Finset.univ.image ρ, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Algebra.adjoin_int, w044465.2.1]; rfl⟩⟩
  obtain ⟨S, s1, s2⟩ := sh.out
  have hy : w947202 P 𝒬 S := ⟨ok, Ne.isUnit fun o => sh.w739279.2.1.w825663 ((map_eq_zero (Rat.castHom ℂ)).1
    ((w142603 _ _).trans (sh.w739279.1 ▸ o))), ex,
    fun ε g gi => w965568 P H 𝒬 sh.w739279.1 sh.inv S s2 ε g gi (ex ε)⟩
  have d := (Nat.factorial_dvd_factorial (w349825 w779923 (j := 91) (n := 99) (by omega) R)).trans d
  have c := @v537254 _ _ _ _ _ _ _ _ _ _ g sh.sz.1 sh.sz.2.2.2.2 pd w001567 _ _ _ hy w109143 w337609 N
  refine ⟨fun p e hp u he k _ _ _ x hx => ?_, fun 𝔪 h u => ?_⟩
  · have := RingHom.ker_isPrime x
    obtain ⟨U, _, _, ι, G, -, -, q, un, -, w368920, i, w087246, w105579, -⟩ := c w314287 d hp u (RingHom.ker x)
      ((map_natCast x p).trans (CharP.cast_eq_zero k p))
    obtain ⟨y, rfl, -⟩ := w167885.R.w715738 w368920 x w087246 w105579
    have l : A 91 R < p := lt_of_not_ge fun o => u ((hp.dvd_factorial.2 o).trans d)
    exact w497288 hy hp he hx (w959692 i y) ⟨map_ofNat y 2 ▸ un.1.map y, w142603 s.L y ▸ un.2.map y⟩
      (nz g sh.sz.1 sh.sz.2.2.2.2 s1 (((w975141 g).up (i := 4) (j := 91)).trans_lt l) k)
      (sh.w739279.1 ▸ sh.lang p e k hp ((w214441 91 R).trans_lt l) he)
  let := Ideal.Quotient.field 𝔪
  obtain ⟨p, _⟩ := CharP.exists (B ⧸ 𝔪)
  obtain hp | rfl := CharP.char_is_prime_or_zero (B ⧸ 𝔪) p
  · have o : (p : B) ∈ 𝔪 := Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ p).trans (CharP.cast_eq_zero _ p))
    obtain ⟨U, _, _, ι, G, n, υ, q, -, a1, a2, a3, w560602, w531508, w142267, a7, w955566⟩ := c w314287 d hp
      (fun v => u (𝔪.mem_of_dvd (Nat.cast_dvd_cast v) o)) 𝔪 o
    have l := w349825 w779923 (j := 70) (n := 99) (by omega) N
    have z {a : U} (h : w901829 (A 70 N) υ a) : w901829 (w733626 F N) υ a := h.imp fun _ h =>
      ⟨⟨h.1.1.trans l, fun m => (h.1.2 m).trans (Int.ofNat_le.2 l)⟩, h.2⟩
    exact ⟨U, _, ‹_›, ι, G, n, υ, q, a1, a2, a3, w560602, w531508, ⟨w142267.1.trans l, w142267.2.1, w377051 w142267.2.2 l⟩, fun i => z (a7 i),
      fun b d a o cn => (w955566 b d a o cn).imp (fun h i => z (h i)) fun h i => z (h i)⟩
  · have := CharP.charP_to_charZero (B ⧸ 𝔪)
    have : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P h => by
      rcases eq_or_ne P ⊥ with rfl | o
      · refine eq_bot_iff.2 fun x u => ?_
        have := Int.isUnit_iff.1 (Ideal.mem_jacobson_bot.1 u x)
        exact show x = 0 by nlinarith [this.resolve_right (by nlinarith)]
      · have := h.isMaximal o
        exact Ideal.jacobson_eq_self_of_isMaximal
    have := finite_of_finite_type_of_isJacobsonRing ℤ (B ⧸ 𝔪)
    exact absurd (isField_of_isIntegral_of_isField (algebraMap ℤ (B ⧸ 𝔪)).injective_int (Field.toIsField _)) Int.not_isField

end w399838.C.w812906
