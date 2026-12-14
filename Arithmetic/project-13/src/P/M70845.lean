import P.M45656
import P.M83655

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w357961.w560388.w846893 w439130.V w439130.V.v817492 w439130.V.w618655 v896959
open w439130.w906888 w439130.w906888.w487073 w439130.v274497
open w439130.One (lead w255620 w652294 w006416)
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open w439130.V.w214750.v126221 (subst)
open w351061 (ht)
open Fintype (card)

namespace w889061

theorem w586498 {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : v992012 g Q) (hg : g ≤ g') :
    v992012 g' Q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w330270 {σ : Type} {r : ℕ} {𝓛 : v963597 σ r} {g g' : ℕ} (h : 𝓛.v074912 g) (hg : g ≤ g') :
    𝓛.v074912 g' :=
  ⟨h.1.trans hg, fun i => w586498 (h.2.1 i) hg, fun i => w586498 (h.2.2 i) hg⟩

theorem w006478 {γ ι ζ φ μ κ : Type} {𝒜 : w712604 γ ι ζ φ μ κ} {g g' : ℕ} (h : 𝒜.v074912 g)
    (hg : g ≤ g') :
    𝒜.v074912 g' :=
  ⟨w586498 h.1 hg, fun j f i => w586498 (h.2.1 j f i) hg, fun j f =>
      w586498 (h.2.2.1 j f) hg,
    fun i => w586498 (h.2.2.2 i) hg⟩

variable {s r : ℕ} {φ R : Type} [CommRing R] {P : w308973 s r φ} {z : v295377 s r φ R}

theorem w771325 {W T θ g g' : ℕ} (h : P.w626514 W T θ g) (hg : g ≤ g') : P.w626514 W T θ g' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j =>
      ⟨(h.2.2.2.2.1 j).1.trans hg, fun k => ((h.2.2.2.2.1 j).2 k).trans hg⟩,
    h.2.2.2.2.2⟩

theorem v339674 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.v502187 z q) : P.v502187 z q' :=
  ⟨fun l => hq _ (h.1 l), fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j => ⟨hq _ (h.2.2 j).1, fun f i => hq _ ((h.2.2 j).2 f i)⟩⟩

omit [CommRing R] in
theorem w521811 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.v960255 z q) :
    P.v960255 z q' :=
  ⟨fun l => ⟨hq _ (h.1 l).1, fun k => hq _ ((h.1 l).2 k)⟩, fun a =>
      ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j f i => hq _ (h.2.2 j f i)⟩

theorem w156194 {F : Type} [Field F] {P : w308973 s r φ} {z : v295377 s r φ F} {D W T e t : ℕ}
    (hz : P.w077896 z D W T e t) (hu : P.v502187 z (· ≠ 0)) (j : Option (Fin (s + 1))) (f : φ) :
        z.β j f ≠ 0 := by
  rcases j with _ | j
  · rw [(hz.2 f).2.1]; exact pow_ne_zero _ (hu.1 _)
  · intro h0
    have hj := ((hz.2 f).2.2 j).2.2.2
    rw [h0, zero_mul, zero_mul] at hj
    refine (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hu.1 l))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (hu.2.2 j).2 f i))) hj.symm

theorem w559675 {s r K : ℕ} (hK : s + r ≤ K) : card (v696134 s r) + 1 ≤ 5 * (K + 1) ^ 2 := by
  simp only [v696134, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  nlinarith

theorem w720444 {K s r l D W len w301920 w162877 w879939 Y : ℕ} (hK : s + r ≤ K)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hlen : len ≤ 10 * (2 ^ l + 1) * ((s + r + 1) * (D + 2)) ^ 3)
    (w788139 : w301920 ≤ (w162877 + 1) * (s + r + 2) ^ 3)
    (w388551 : w162877 ≤ (W + 2) ^ (4 * K)) (w052936 : w879939 + 1 ≤ 5 * (K + 1) ^ 2) :
    2 ^ l + 1 + len + w301920 + r * (s + 1) + (s + 1 + 1) * (w162877 + 1) * (w879939 + 1) ≤ Y := by
  have c1 : len ≤ 10 * (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 := hlen.trans (by gcongr)
  have c2 : w301920 ≤ ((W + 2) ^ (4 * K) + 1) * (K + 2) ^ 3 := w788139.trans (by gcongr)
  have w915672 : r * (s + 1) ≤ K * (K + 1) := by gcongr <;> omega
  have w905775 : (s + 1 + 1) * (w162877 + 1) * (w879939 + 1) ≤
      (K + 2) * ((W + 2) ^ (4 * K) + 1) * (5 * (K + 1) ^ 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) w052936
  have hX : 2 ^ l + 1 ≤ (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)
  rw [hY]
  linarith

theorem w917806 {π ι R : Type} [CommRing R] (c : π → R) (P : MvPolynomial (π ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι R)) (P.coeff a) =
      C ((P.coeff a : R)) by simp, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rcases v with v | v
  · simp [totalDegree_C]
  · have hX : (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with h | h
      · simp [Subsingleton.elim (X v : MvPolynomial ι R) 0]
      · simp [totalDegree_X]
    simpa using Nat.mul_le_mul_left (a (Sum.inr v)) hX

theorem v532875 {π ι R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : π → R)
    (P : MvPolynomial (π ⊕ ι) ℤ) : (subst c P).map f = subst (fun g => f (c g)) P := by
  unfold subst
  have : (MvPolynomial.map f).comp (aeval (R := ℤ)
      (Sum.elim (fun k => C (c k)) (X : ι → MvPolynomial ι R))).toRingHom
      = (aeval (R := ℤ) (Sum.elim (fun k => C (f (c k)))
          (X : ι → MvPolynomial ι R'))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp
    · rcases v with v | v <;> simp
  exact congrArg (fun φ : MvPolynomial (π ⊕ ι) ℤ →+* MvPolynomial ι R' => φ P) this

theorem w178469 {σ ν R R' : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R']
    (f : R →+* R')
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) : (v882934 ρ).map f = v882934 fun i => (ρ i).map f := by
  unfold v882934
  rw [show (MvPolynomial.map f) _ = (MvPolynomial.map f : MvPolynomial (σ ⊕ ν) R →+* _) _ from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

theorem w138514 (hL : v748001.w800262) {c c' : ℕ} {a : WittVector p S}
    (h : w130144 p K n w c a)
    (hc : c ≤ c') : w130144 p K n w c' a := fun j hj => by
  have hle : (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤
      (c' : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S w).1 hle (h j hj)

private theorem w975627 (hL : v748001.w800262) (c : ℕ) (m : ℤ) :
    w130144 p K n w c (m : WittVector p S) :=
  w138514 hL (c := 0) (by simpa using (hL p K n η S w).2.2.2.2.1 m) (Nat.zero_le c)

private theorem w545328 (hL : v748001.w800262) (a : WittVector p K) :
    w130144 p K n w ((0 : ℕ) : ℝ) (WittVector.map (algebraMap K S) a) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using (hL p K n η S w).2.1

private theorem w385127 (hL : v748001.w800262) {c c' : ℕ} {a b : WittVector p S}
    (ha : w130144 p K n w c a)
    (hb : w130144 p K n w c' b) : w130144 p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

private theorem w475776 (hL : v748001.w800262) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, w130144 p K n w c (f i)) : w130144 p K n w c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (w130144 p K n w c)
      (fun _ _ ha hb => ((hL p K n η S w).2.2.2.2.2.1 c _ _ ha hb).1)
    (by simpa using w975627 hL (w := w) c 0) h

private theorem w718207 (hL : v748001.w800262) {c : ℕ} {a : WittVector p S}
    (ha : w130144 p K n w c a) (m : ℕ) :
    w130144 p K n w (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using w975627 hL (w := w) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact w385127 hL ih ha

private theorem w174894 (hL : v748001.w800262) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℕ)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, w130144 p K n w (c i) (f i)) :
    w130144 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using w975627 hL (w := w) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w385127 hL (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Span

theorem w995686 (hL : v748001.w800262) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {S : Type}
    [CommRing S] [Algebra K S] (n : ℕ) {γ ι : Type} (c : γ → WittVector p K)
        (x : ι → WittVector p S)
    (E : WittVector p S) (A : MvPolynomial (γ ⊕ ι) ℤ) :
    w130144 p K n (fun o : Option ι => o.elim E x) ((A.totalDegree + 1 : ℕ) : ℝ)
      (E * w021680 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
  classical
  set w : Option ι → WittVector p S := fun o => o.elim E x
  have w329077 : ∀ v : γ ⊕ ι, w130144 p K n w ((1 : ℕ) : ℝ)
      (Sum.elim (fun g => WittVector.map (algebraMap K S) (c g)) x v) := by
    rintro (g | l)
    · exact w138514 hL (w545328 hL (c g)) zero_le_one
    · exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 (some l)
  have hA : w130144 p K n w (A.totalDegree : ℝ)
      (w021680 (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
    unfold w021680
    rw [coe_eval₂Hom, eval₂_eq]
    refine w475776 hL _ _ fun d hd => ?_
    refine w138514 hL (c := 0 + ∑ i ∈ d.support, d i * 1)
      (w385127 hL (w975627 hL _ _)
          (w174894 hL _ _ _ fun i _ => w718207 hL (w329077 i) _)) ?_
    simpa [Finsupp.sum] using le_totalDegree hd
  rw [add_comm]
  exact w385127 hL (by exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 none) hA

theorem w801883 {p : ℕ} [Fact p.Prime] {m : ℕ} {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν]
    {ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)} {θ k k' : ℕ} {Q : w007973 K (m + 1) (σ ⊕ ν)}
    (h : w648973 p m ρ θ k Q) (hk : k ≤ k') : w648973 p m ρ θ k' Q := by
  obtain ⟨E, hE, hQ⟩ := h
  have hd : ∀ {ι : Type} (dep : ι → ℕ), w271546 p dep K 1 (k : ℝ) ≤ w271546 p dep K 1 (k' : ℝ) := fun dep =>
    restrictSupport_mono K (Set.ofPred_subset_ofPred.2 fun _ ha => le_trans ha (Nat.cast_le.2 hk))
  refine ⟨E, hE.trans hk, mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (hd _))) (hd _) hQ⟩

end w889061

open w889061 w889061.w626514 in
theorem w206113 : w889061 := by
  intro w862524 w479239 w951566 w570170 w060429 w193656 w251785 w696288 F _ _ K k L s r 𝓛 c x V A J hk w394241 hs hr hK
      w277716 w552858 w513829 w774704
  by_contra hno
  obtain ⟨w989778, hyA⟩ : ∃ n, n = 2 * L + 40 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * w989778 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ n, n = l + 10 * K + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n, n = K * 2 ^ l * (l + 10 * K + 10) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ n, n = l + K * (10 * K + 15 + w989778) + 1 := ⟨_, rfl⟩
  obtain ⟨w917920, w883883⟩ : ∃ n, n = K * (K * (10 * K + 15 + w989778) + w989778 + 5) + 3 := ⟨_, rfl⟩
  obtain ⟨hK1, w352298, w432260, w602375, hKW, hθ, w630199, hB, w791650⟩ :=
      w849280 hk w394241 hs hr hK hyA hl hD hW hT w883883
  obtain ⟨w974970, w220496⟩ : ∃ n, n = W + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨w141995, w723505⟩ : ∃ n, n = v538031 (2 ^ l + 2) 2 (D + 1) := ⟨_, rfl⟩
  obtain ⟨G2, w688451⟩ : ∃ n, n = v538031 0 2 w974970 := ⟨_, rfl⟩
  have w307648 : w141995 ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
      w723505 ▸ (w479239 _).2.1 _ _
  have w129781 : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
      w688451 ▸ w220496 ▸ (w479239 _).2.1 _ _
  obtain ⟨w315688, w711106⟩ : ∃ n, n = s + r + D + W + T + w141995 + G2 + (W + 2) ^ (4 * K) + 2 ^ 2 ^ L :=
      ⟨_, rfl⟩
  obtain ⟨w153652, w822889⟩ : ∃ n, n = (w315688 + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l :=
      ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ n, n = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1) :=
          ⟨_, rfl⟩
  obtain ⟨w983202, w295084⟩ : ∃ n, n = (w153652 + 2) ^ 100 + Y := ⟨_, rfl⟩
  obtain ⟨hTop, w167856⟩ := w719260 hk w394241 hs hr hK hyA hl hD hW w307648 w129781 (hT ▸ w711106) w822889 hY w295084
  have hXC : w315688 + 2 ≤ w153652 := by
    have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (w315688 + 2); rw [w822889]; omega
  have hCF : w153652 + 2 ≤ w983202 := by
    have := Nat.le_self_pow (by norm_num : (100 : ℕ) ≠ 0) (w153652 + 2); rw [w295084]; omega
  have w776516 : w983202 + 2 ≤ 2 ^ 2 ^ w281435 K k L s :=
    (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _).trans hTop
  have w034111 : G2 ≤ w315688 := by rw [w711106]; omega
  have w898405 : 2 ^ 2 ^ L ≤ w315688 := by rw [w711106]; omega
  have w316499 : ∀ y : F, 0 ≤ ht y := fun y =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have w244452 : 0 ≤ v319926 c := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ => w316499 _)
  have hfe : 1 ≤ w697787 F := (w862524 F).1 ▸ ((w862524 F).2 1).1
  have w248608 : w697787 F ≤ w067547 (2 ^ w281435 K k L s) F :=
    (w862524 F).1 ▸ ((w862524 F).2 1).2.2 _ Nat.one_le_two_pow
  have w632629 : 0 ≤ J := le_trans (by have := ((w862524 F).2 (2 ^ w281435 K k L s)).1; positivity) w513829

  have w986481 : 0 < 2 ^ 2 ^ L := by positivity
  have w056908 : 0 < 2 ^ l := by positivity
  have w111568 : ((v538031 0 2 w974970 : ℕ) : ℝ) * (v319926 c + w697787 F) ≤ J := by
    refine le_trans ?_ w513829
    rw [← w688451]
    have : (G2 : ℝ) ≤ ((2 ^ 2 ^ w281435 K k L s : ℕ) : ℝ) := by exact_mod_cast (by omega : G2 ≤ _)
    gcongr
  obtain ⟨e, he, w047492⟩ := w060429 (2 ^ l) D
  obtain ⟨φ, hφ, P, w925386, w821411, w976004⟩ :=
      w251785 F K k s r D W T (r * (l - w989778 - 4)) w917920 w974970 𝓛 c x V A J hk hs hK w432260
    w602375 hKW hθ w630199 (w220496 ▸ Nat.le_add_right _ _)
            (w330270 w277716 (w220496 ▸ Nat.le_add_left _ _)) w552858 w111568 w774704 hno
  rw [← w688451] at w821411
  obtain ⟨z₀, a₀, b₀, hzx, w318535, w459090, w800057, hrel, hinf, hfin, horder⟩ := w976004 e
  replace he : e ≤ w141995 := by rw [w723505]; exact he
  obtain ⟨ι, hι, 𝒜, w179842, h𝒜, w375063, w147230⟩ := w193656 s r D W T (r * (l - w989778 - 4)) e G2 w315688 φ P 𝓛
    (w771325 w821411 w034111) (w330270 w277716 w898405) (by rw [w711106]; omega)
  obtain ⟨len, hlen, w002935, w887369, w732620⟩ := w047492 s r W T (r * (l - w989778 - 4)) (2 ^ l) G2 w153652 φ P
    (w771325 w821411 (by omega)) w432260 hB (by
      beta_reduce; rw [← w723505]; have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (w315688 + 2); omega)

  have w898823 : ∀ {R : Type} [CommRing R] (c' : 𝓛.γ → R) (i : Fin r),
      (subst c' (𝓛.ρ i)).totalDegree ≤ 2 ^ 2 ^ L :=
    fun c' i => (w917806 c' _).trans (w277716.2.2 i).1
  have hCA : ∀ (p : ℕ) [Fact p.Prime], w983202 < p → ∀ c', 𝒜.w267112 p (2 ^ l + 1) w983202 len w002935 c' := by
    intro p _ hp c' S _ _ w394176 E
    dsimp only
    intro hE
    have w357838 : w153652 < p := by omega
    obtain ⟨z, w604158, w302574, w481074, w512075, w419629, w970267⟩ :=
      w375063 (WittVector p S) (fun g => WittVector.map (algebraMap (w357961.w080701.w702044 p) S)
          (c' g)) w394176 E hE
    obtain ⟨Q, hQa, w715335, w308868⟩ := w570170 p (w357961.w080701.w702044 p) (Fin s) (Fin r)
        (fun i => subst c' (𝓛.ρ i)) K (2 ^ L)
      l w989778 (2 ^ l) (by simpa using hr) (by simpa using hK) (fun i => w898823 c' i)
          (by omega) le_rfl w352298 w791650
    rw [Fintype.card_fin, ← hW] at hQa w715335
    rw [← hD] at hQa
    have w416322 : T - 1 = l + K * (10 * K + 15 + w989778) := by omega
    have hq : ∀ a, (∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (w315688 + 2) ^ 20 ∧
        a = E * w021680 (fun g => WittVector.map (algebraMap (w357961.w080701.w702044 p) S) (c' g)) w394176 A) →
        w130144 p (w357961.w080701.w702044 p) (2 ^ l + 1) (fun o : Option ι => o.elim E w394176) (w153652 : ℝ) a := by
      rintro a ⟨A', hA', rfl⟩
      exact w138514 w951566 (w995686 w951566 p _ _ c' w394176 E A') (by omega)
    have w851637 : w092630 p (w357961.w080701.w702044 p) z.x (v882934 fun i => subst c' (𝓛.ρ i)) =
        eval z.x (v882934 fun i => subst
            (fun g => WittVector.map (algebraMap (w357961.w080701.w702044 p) S) (c' g))
          (𝓛.ρ i)) := by
      simp only [w092630, coe_eval₂Hom, eval₂_eq_eval_map, w178469, v532875]
    have hc := w732620 p w357838 (w357961.w080701.w702044 p) S (Option ι) (fun i => subst c' (𝓛.ρ i)) Q z
      (fun o : Option ι => o.elim E w394176) (fun i => (w898823 c' i).trans (by omega)) hQa
      (w801883 w715335 (by omega)) (by rw [w416322]; exact w308868) w604158
      (v339674 (fun a ⟨h1, a', h2, h3⟩ => ⟨hq a h1, a', h2, hq a' h3⟩) w302574)
      (by obtain ⟨h1, a', h2, h3⟩ := w481074; rw [w851637]; exact ⟨hq _ h1, a', h2, hq _ h3⟩)
      (w521811 hq w512075) w983202 (by omega)
    have e1 : v064536 (fun i => (subst c' (𝓛.ρ i)).map
        (WittVector.map (algebraMap (w357961.w080701.w702044 p) S))) z =
        fun i => w021680 (fun g => WittVector.map (algebraMap (w357961.w080701.w702044 p) S) (c' g)) w394176
            (𝒜.ρ i) := by
      funext i; simp only [v532875]; exact w970267 i
    have w195375 := fun j f => (w419629 j f).1
    have w117257 : ∀ j f, P.v493246 z j f = fun i =>
        E * w021680 (fun g => WittVector.map (algebraMap (w357961.w080701.w702044 p) S) (c' g)) w394176
            (𝒜.z j f i) :=
      fun j f => funext (w419629 j f).2
    rw [e1] at hc
    simp only [w195375, w117257] at hc
    simpa only [add_tsub_cancel_right] using hc

  rw [← w688451] at w318535 w800057
  obtain ⟨t, w710418, hD0, w034343, w610867⟩ := w147230 F c z₀ (fun a => ht a ≤ (G2 : ℝ) * J) w318535 w459090
    (by rw [hzx]; simpa [MvPolynomial.coe_aeval_eq_eval] using w552858.w746881) w800057
  have w819848 : 2 ^ l + 1 + len + card ι + card (Fin r × Option (Fin s)) +
      card (Option (Fin (s + 1))) * (card φ + 1) * (card (v696134 s r) + 1) ≤ Y := by
    have := w720444 hK hY hlen w179842 w925386 (w559675 (s := s) (r := r) hK)
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using this
  have w927910 : (G2 : ℝ) ≤ w983202 := by exact_mod_cast (by omega : G2 ≤ w983202)
  refine w696288 𝓛.γ ι (v696134 s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) 𝒜
      (2 ^ l + 1) len Y w983202 w002935
    (Nat.succ_pos _) w819848 (by omega) (by have := w277716.1; omega)
        (w006478 h𝒜 (by omega)) hCA F J c t
    (fun _ => a₀) (fun _ => b₀) ?_ (fun i =>
        (w710418 i).trans (mul_le_mul_of_nonneg_right w927910 w632629)) hD0 ?_
    (fun i => (w610867 i).trans (hrel i)) ?_ ?_ ?_
  · have h1 : ((w983202 : ℝ) + 2) ^ ((Y + 2) ^ 10 ^ 20) ≤ ((2 ^ 2 ^ w281435 K k L s : ℕ) : ℝ) := by
      exact_mod_cast hTop
    have h2 := ((w862524 F).2 _).2.2 _ w167856
    refine le_trans ?_ w513829
    have h3 : 0 ≤ v319926 c + w067547 ((Y + 2) ^ 10 ^ 20) F :=
        add_nonneg w244452 (by linarith [((w862524 F).2 ((Y + 2) ^ 10 ^ 20)).1])
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (by gcongr)
  · intro j f h
    have := (w034343 j f).1
    rw [h, zero_div] at this
    exact w156194 w318535 w459090 j f this.symm
  · intro j w i; rw [(w034343 j _).2 i]; exact hinf j w i
  · intro j w i; rw [(w034343 j _).2 i]; exact hfin j w i
  · intro i _
    have w990265 : (fun f => w021680 c t (𝒜.β (w002935 i) f) / w021680 c t 𝒜.D) = z₀.β (w002935 i) :=
        funext fun f => (w034343 _ f).1
    rw [w990265]
    exact horder (w002935 i) fun j' h => w887369 i j' h

end w439130.w078010

end

namespace w439130.w078010
open w439130.V.v817492

private lemma w616505 (m : ℕ) : m < 2 ^ 2 ^ m :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private lemma w054702 (g d b X : ℕ) (hg : g ≤ (d + b + 2) ^ X) (hb : d + 2 ≤ b)
    (hX : 1 ≤ X) : g + 2 ≤ (4 * b) ^ X := by
  have h1 : (d + b + 2) ^ X ≤ (2 * b) ^ X := Nat.pow_le_pow_left (by omega) X
  have h2 : 2 ≤ (2 * b) ^ X :=
    calc 2 ≤ (2 * b) ^ 1 := by rw [pow_one]; omega
      _ ≤ (2 * b) ^ X := Nat.pow_le_pow_right (by omega) hX
  have h3 : 2 ≤ 2 ^ X :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX
  have h4 : (4 * b) ^ X = 2 ^ X * (2 * b) ^ X := by rw [← mul_pow]; ring_nf
  rw [h4]
  nlinarith

private lemma w988879 (m d k : ℕ) (hm : 1 ≤ m) :
    (2 ^ m + 2) * ((d + 11) ^ k * (d + 3)) ≤ 2 ^ (m + (k + 2) * (d + 11)) := by
  have e1 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]; omega
  have e2 : (d + 11) ^ k ≤ 2 ^ (k * (d + 11)) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul' 2 k (d + 11)).symm
  have w694113 : d + 3 ≤ 2 ^ (d + 11) :=
    le_trans (by omega) (Nat.lt_two_pow_self (n := d + 11)).le
  calc (2 ^ m + 2) * ((d + 11) ^ k * (d + 3))
      ≤ 2 ^ (m + 1) * (2 ^ (k * (d + 11)) * 2 ^ (d + 11)) :=
        Nat.mul_le_mul e1 (Nat.mul_le_mul e2 w694113)
    _ = 2 ^ (m + 1 + k * (d + 11) + (d + 11)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (m + (k + 2) * (d + 11)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma w135075 (hF : w575420) (d L : ℕ) :
    w903182 d L ≤ (d + 2 ^ 2 ^ (L + 8 * (d + 3)) + 2) ^ ((d + 11) ^ 1458) := by
  have h := (hF d).2.1 (9 ^ 3) (2 ^ 2 ^ (L + 8 * (d + 3)))
  rw [show 2 * 9 ^ 3 = 1458 by norm_num] at h
  exact h

theorem w590886 : w242755 := by
  intro hF d L
  have hB : d + 2 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    le_trans (by omega) (w616505 (L + 8 * (d + 3))).le
  have hX : ∀ k, 1 ≤ (d + 11) ^ k := fun k => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 := w054702 _ _ _ _ (w135075 hF d L) hB (hX 1458)
  have h4 : 4 * 2 ^ 2 ^ (L + 8 * (d + 3)) = 2 ^ (2 ^ (L + 8 * (d + 3)) + 2) := by
    rw [pow_add]; ring
  have w328243 : L + 8 * (d + 3) + (1458 + 2) * (d + 11) = L + w694436 d := by
    simp only [w694436]; omega
  calc (w903182 d L + 2) ^ (d + 3)
      ≤ ((4 * 2 ^ 2 ^ (L + 8 * (d + 3))) ^ ((d + 11) ^ 1458)) ^ (d + 3) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ (L + 8 * (d + 3)) + 2) * ((d + 11) ^ 1458 * (d + 3))) := by
        rw [h4, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3) + (1458 + 2) * (d + 11)) :=
        Nat.pow_le_pow_right (by norm_num) (w988879 _ d 1458 (by omega))
    _ = 2 ^ 2 ^ (L + w694436 d) := by rw [w328243]

end w439130.w078010

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.V.v817492 w439130.w906888.w487073 w439130.v274497
open w351061 (ht)

namespace w046173

private theorem w552000 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w488754 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ v319926 c := by
  unfold v319926
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => w552000 (c j)]

private theorem w421617 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem w337482 (w378092 : w376003) (d L : ℕ) : 2 ^ 2 ^ L ≤ w903182 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (w378092 d _)

end w046173

open w046173 in
theorem w541444 : w046173 := by
  intro _ hnext w127870 w378092 w455764 hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize w659003 hL
      w647923 w285666
  have hrel : w739731 (w903182 d L) (w903182 d L * v319926 c)
      (w913974 k d x₀ ∘ 𝓛.e) :=
    w127870 k F d n L x₀ 𝓛 c hd h0 h1 hsize w659003 (by omega) hL w647923 w285666
  obtain ⟨w172253, c', hsz', hst', hs', w774704⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (w337482 w378092 d L) hsize) w659003 hrel
  refine ⟨w172253, c', by omega, hmono _ _ w172253 _ _ (w455764 d L) hsz', hst', ?_⟩
  exact w774704.trans (w421617 _ d (w488754 c))

end w439130.w078010

end
