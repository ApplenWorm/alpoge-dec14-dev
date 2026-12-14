import P.M62238

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630 w717044)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

namespace w275460

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem w483777 {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : v129527 S fun _ : κ => m + 1} (hP : P ∈ w051582 p m Γ T κ S) {I : v174850 fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)

omit [Fact p.Prime] in
private theorem w271056 {Γ : ℕ} {κ : Type} {I J : v174850 fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem w566885 {κ : Type} [DecidableEq κ] {I J : v174850 fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : w731930 p I l ≤ w731930 p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold w731930; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem w427623 {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : v129527 S fun _ : κ => m + 1) (J : v174850 fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))

private theorem w014241 {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : w300491 p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

private theorem w038720 {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : w300491 p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((w092630 p K (w317477 p (fun _ : ι => m + 1) K) f).coeff j) =
      (w092630 p K x f).coeff j := by
  set φ := w357961.w560388.w846893.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have w428092 : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (v129527 K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((w092630 p K (w357961.w560388.w846893.w317477 p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (w092630 p K (w357961.w560388.w846893.w317477 p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [w439130.w966260.v542217.w092630, coe_eval₂Hom]
  rw [eval₂_comp_left, w428092]
  refine w014241 _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, w357961.w560388.w846893.w317477,
    WittVector.coeff_mk]
  split
  · rw [hφ, w357961.w560388.w846893.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

private theorem w044200 {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : w300491 p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : w007973 K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => w092630 p K (w317477 p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => w092630 p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact w038720 x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)

end w275460

open w275460 in
theorem w128648 : w438384 → w512360 →
    w932820 → w540152 → w275460 := by
  intro w497603 w668883 w883164 hJI w862524 hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ hQ w307406 hx hu hg
    hI w895881
  obtain ⟨E, hE, hmem⟩ := w307406
  set z := w059907 p m x g with hz
  set U := (w092630 p K z (v882934 ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI w862524 hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : w800910 p m x g Q = ev K _ z Q := rfl
  set 𝔐 := w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)) *
    w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with w672165
  let W' : Submodule K (v129527 S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, w731930 p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
      add_mem' := fun ha hb J h1 h2 => by rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have w539582 : ∀ P ∈ w051582 p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [w483777 hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, w455882, -⟩ := w862524 p K (m + 1) η S w
  have w610183 : w714333 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      w714333 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤ w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => w455882 _ _ a b ha hb
  have w313712 : w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)) ≤
      w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have w220495 : ∀ M ∈ w360719 p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ w271546 p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ w271546 p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, w044200]
    set A := ev K _ (fun i => WittVector.map C (w092630 p K x (ρ i)) +
      w317477 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := w497603 hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => w092630 p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => w092630 p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (w539582 _ (Ideal.mul_mem_right _ _ hH))
    intro J w513829 hJt
    have h1 := w427623 (m := m) A (V * ev K _ z B) J
      (w712334 p K (m + 1) k (fun i : ν => w092630 p K x (ρ i)))
      (w714333 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => w668883 p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => w566885 hI' _) _) hJt))
      (fun I' hI' => w610183 (w427623 (m := m) V (ev K _ z B) I' _ _
        (fun I'' w948653 => hV I'' ((w271056 w948653).trans ((w271056 hI').trans w513829)))
        (fun I'' w948653 => w883164 w862524 hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((w271056 w948653).trans ((w271056 hI').trans w513829)))))
    exact h1
  have w264725 : ∀ P ∈ w717044 p K (m + 1) (t : ℝ) k
      (fun i => w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * w271546 p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact w220495 M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have w632629 : ev K _ z ((w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (v882934 ρ)).coeff 0) =
      (w092630 p K z (v882934 ρ)).coeff 0 := w038720 z _ (Nat.zero_le _)
  have hfin : V * U * w800910 p m x g Q ∈ W' := by
    have := w264725 _ hmem
    rwa [map_mul, map_pow, w632629, ← hU, ← hN, ← mul_assoc] at this
  have w220781 : (V * U - 1) * w800910 p m x g Q ∈ W' :=
    w539582 _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin w220781
  rw [show V * U * w800910 p m x g Q - (V * U - 1) * w800910 p m x g Q =
    w800910 p m x g Q by ring] at this
  exact this I hI w895881

end w439130.w078010
