module
public import P.M14463

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w458571
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : w889322 K A (v973332 dep → ℕ)} {D : ℕ} {n : v973332 dep → ℕ → A}

variable (p c) in
structure w620892 (F : w889322 K A (v973332 dep → ℕ)) (D : ℕ) (n : v973332 dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.v663963 (shift p D)).G (w145762 p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : w532367 p c D n = ∏ l, ∏ i ∈ Finset.range M, v236714 p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem v983619 [DecidableEq ι] (T : v129527 A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ w731930 p I l → T.coeff I = 0 := by
  obtain ⟨M₁, h₁⟩ := Finite.exists_le dep
  obtain ⟨M₂, h₂⟩ := Finite.exists_le fun q : T.support × ι => w731930 p q.1.1 q.2
  refine ⟨max M₁ M₂, fun l => (h₁ l).trans (le_max_left _ _), fun I l hI => ?_⟩
  by_contra h0
  have h3 := h₂ (⟨I, mem_support_iff.2 h0⟩, l)
  have h4 : max M₁ M₂ < p ^ max M₁ M₂ := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have h5 := le_max_right M₁ M₂
  dsimp only at h3
  omega

theorem w036615.w510091 (h : w036615 p F D n) (hc : w653020 p c) : ∃ M ν, w620892 p c F D n M ν := by
  obtain ⟨M, hM, hM'⟩ := v983619 (p := p) (w532367 p c D n)
  obtain ⟨ν, h1, h2, h3⟩ := (h.w061486 hc).w211147 hc K M hM'
  exact ⟨M, ν, hM, fun l i => h.w594841 _ (h1 l i), h2, h3⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem w620892.w109480 (g : w620892 p c F D n M ν) (h : w036615 p F D n) (hc : w653020 p c) (β : v973332 dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈ (F.v663963 (shift p D)).G (w657223 p (Finsupp.single β 1)) := by
  have hβ := β.2
  have hM := g.le β.1.1
  have hl : 0 < dep β.1.1 := by omega
  have h1 := w595270 hc (w400189 K) w877300 w007495 (Finset.univ ×ˢ Finset.range M)
    (L := fun a => a.1) (e := fun a => a.2) (ν := fun a => ν a.1 a.2) (fun a _ => g.mem a.1 a.2)
    (fun a _ => g.nil a.1 a.2) hl (dep β.1.1 - 1 - β.1.2)
  rw [Finset.prod_product, ← g.eq, Finset.sum_eq_single (β.1.1, dep β.1.1 - 1 - β.1.2)
    (fun a _ ha => ite_eq_right fun e => ha (Prod.ext e.1 e.2))
    (fun ha => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩) ha),
    ite_eq_left ⟨rfl, rfl⟩] at h1
  refine (F.v663963 _).mono (fun _ => w875984.w890937) ?_
  simpa using sub_mem (h.w058716 hc β hl) h1

theorem w620892.lead (g : w620892 p c F D n M ν) (h : w036615 p F D n) (hc : w653020 p c) (a : v174850 dep) :
    ∏ β : v973332 dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.v663963 (shift p D)).G (w657223 p a) := by
  have hle : ∀ a s : v174850 dep, w657223 p a s → w449706 p a s := fun _ _ h => ⟨h.1, h.2.le⟩
  have hn : ∀ β, n β D ∈ (F.v663963 (shift p D)).G (w449706 p (Finsupp.single β 1)) := fun β =>
    (F.v663963 _).mono (by rintro _ rfl; rw [pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩) (h.w916649 β 0)
  have := (F.v663963 (shift p D)).w049549 w941058 hle w372362 Finset.univ
    (fun β _ => (F.v663963 _).v027533 w941058 (hn β) (a β))
    fun β _ => (F.v663963 _).w244032 w941058 hle w372362 (hn β) (g.w109480 h hc β) (a β)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single] using this

omit [DecidableEq ι] in
theorem w592792 {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : v973332 dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun β _ => ⟨β.1.1, β.1.2⟩) (fun β _ => by simpa using β.2) (fun β _ γ _ e => ?_)
    (fun a ha => ⟨v958399 a.1 a.2 (by simpa using ha), Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2) e))

theorem w620892.v779970 (g : w620892 p c F D n M ν) (h : w036615 p F D n) (hc : w653020 p c) (z : ι → ℤ) :
    ∏ β : v973332 dep, w360443 c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : v973332 dep, ∏ k ∈ Finset.range (β.1.2 + 1), w360443 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := v544855 (p := p)
  have w974735 : ∀ w w' : v973332 dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i => w360443 c (dep l) (z l : WittVector p A) (ν l i) with he
  have h1 : ∏ β : v973332 dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [w592792 fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (w664217 p A z) (w532367 p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    exact Finset.prod_congr rfl fun i _ => w299789 (w400189 K) z l i _
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.w143685 _ fun l _ => F.w143685 _ fun i _ =>
      w336014 hc.zero (F.w901464 (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.w035970 w974735 _ fun l _ => F.w035970 w974735 _ fun i hi => ?_
    refine w693599 hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.w901464 (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact w974735 _ _ (hs.v660036 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [← h.w990030 hc, h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => w974735 w w' hw) h4 h3

end w357961.w560388.w846893.w458571
