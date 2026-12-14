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
structure w620892 (F : w889322 K A (v973332 dep → ℕ)) (D : ℕ) (n : v973332 dep → ℕ → A) (M : ℕ)
    (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.v663963 (shift p D)).G (w145762 p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : w532367 p c D n = ∏ l, ∏ i ∈ Finset.range M, v236714 p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem v983619 [DecidableEq ι] (T : v129527 A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ w731930 p I l → T.coeff I = 0 := by
  obtain ⟨N, hN⟩ := (T.support.image fun I => ∑ l, w731930 p I l).exists_le
  refine ⟨N + ∑ l, dep l, fun l => le_add_left (Finset.single_le_sum (by simp) (Finset.mem_univ l)),
    fun I l h => by_contra fun hI => ?_⟩
  have := (Finset.single_le_sum (f := w731930 p I) (by simp) (Finset.mem_univ l)).trans
    (hN _ (Finset.mem_image_of_mem _ (mem_support_iff.2 hI)))
  have := Nat.lt_pow_self (n := N + ∑ l, dep l) (Fact.out : p.Prime).one_lt
  omega

theorem w036615.w510091 (h : w036615 p F D n) (hc : w653020 p c) : ∃ M ν, w620892 p c F D n M ν := by
  obtain ⟨M, hd, hM⟩ := v983619 (p := p) (w532367 p c D n)
  obtain ⟨ν, hm, hn, e⟩ := (h.w061486 hc).w211147 hc K M hM
  exact ⟨M, ν, hd, fun l i => h.w594841 _ (hm l i), hn, e⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem w620892.w109480 (g : w620892 p c F D n M ν) (h : w036615 p F D n) (hc : w653020 p c) (β : v973332 dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈
      (F.v663963 (shift p D)).G (w657223 p (Finsupp.single β 1)) := by
  have hl : 0 < dep β.1.1 := (Nat.zero_le _).trans_lt β.2
  have hi : dep β.1.1 - 1 - β.1.2 < M := by have := β.2; have := g.le β.1.1; omega
  have h1 := w595270 (c := c) hc (w400189 K) w877300 w007495
    (F := F.v663963 (shift p D)) (Finset.univ ×ˢ Finset.range M)
    (fun a _ => g.mem a.1 a.2) (fun a _ => g.nil a.1 a.2) hl
    (dep β.1.1 - 1 - β.1.2)
  simp only [Finset.prod_product, ← g.eq, Finset.sum_product_right, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.mem_range, hi, if_true] at h1
  have h2 := sub_mem (h.w058716 hc β hl) h1
  rw [sub_sub_sub_cancel_left] at h2
  exact (F.v663963 _).mono (fun _ hs => w875984.w890937 hs) h2

theorem w620892.lead (g : w620892 p c F D n M ν) (h : w036615 p F D n) (hc : w653020 p c) (a : v174850 dep) :
    ∏ β : v973332 dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.v663963 (shift p D)).G (w657223 p a) := by
  have hy : ∀ β, n β D ∈ (F.v663963 (shift p D)).G (w449706 p (Finsupp.single β 1)) := fun β =>
    (F.v663963 _).mono (fun s hs => by rw [hs, pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩)
      (h.w916649 β 0)
  have key := (F.v663963 (shift p D)).w049549 (R' := w657223 p) w941058 (fun _ _ h => ⟨h.1, h.2.le⟩)
    w372362 Finset.univ (a := fun β => a β • Finsupp.single β 1)
    (x := fun β => ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β) (y := fun β => n β D ^ a β)
    (fun β _ => (F.v663963 _).v027533 w941058 (hy β) _) fun β _ =>
      (F.v663963 _).w244032 (R' := w657223 p) w941058 (fun _ _ h => ⟨h.1, h.2.le⟩) w372362 (hy β)
        (g.w109480 h hc β) _
  simpa only [Finsupp.smul_single_one, Finsupp.univ_sum_single] using key

omit [DecidableEq ι] in
theorem w592792 {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : v973332 dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  refine Eq.trans ?_ (Finset.prod_sigma Finset.univ (fun l => Finset.range (dep l))
    (fun x => g x.1 x.2))
  exact Finset.prod_bij' (fun β _ => ⟨β.1.1, β.1.2⟩) (fun x hx => ⟨(x.1, x.2), by simpa using hx⟩)
    (fun β _ => by simpa using β.2) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

private theorem w917651 {S : (v973332 dep → ℕ) → Prop} (hS : ∀ w w', S w → S (w + w'))
    (E : ι → ℕ → A) (hE : ∀ l i, E l i ∈ F.G fun _ => True)
    (w745764 : ∀ l i, dep l ≤ i → E l i - 1 ∈ F.G S) (hM : ∀ l, dep l ≤ M) :
    ∏ β : v973332 dep, E β.1.1 (dep β.1.1 - 1 - β.1.2) - ∏ l, ∏ i ∈ Finset.range M, E l i ∈ F.G S := by
  have e : ∀ l, ∏ i ∈ Finset.range M, E l i =
      (∏ k ∈ Finset.range (dep l), E l (dep l - 1 - k)) * ∏ i ∈ Finset.Ico (dep l) M, E l i :=
    fun l => by rw [Finset.prod_range_reflect (E l), Finset.prod_range_mul_prod_Ico _ (hM l)]
  rw [w592792 fun l k => E l (dep l - 1 - k), Finset.prod_congr rfl fun l _ => e l,
    Finset.prod_mul_distrib, show ∀ x q : A, x - x * q = -((q - 1) * x) from fun _ _ => by ring]
  exact neg_mem (F.mul (fun w w' hw _ => hS w w' hw)
    (F.w035970 hS _ fun l _ => F.w035970 hS _ fun i hi =>
      w745764 l i (Finset.mem_Ico.1 hi).1)
    (F.w143685 _ fun l _ => F.w143685 _ fun i _ => hE l _))

theorem w620892.v779970 (g : w620892 p c F D n M ν) (h : w036615 p F D n) (hc : w653020 p c) (z : ι → ℤ) :
    ∏ β : v973332 dep, w360443 c (dep β.1.1) (z β.1.1 : WittVector p A)
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : v973332 dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        w360443 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  rw [← h.w990030 hc z, g.eq]
  simp only [map_prod, w299789 (w400189 (A := A) K)]
  refine w917651 (fun w w' hw => hw.trans (Finset.sum_le_sum fun β _ => by gcongr; simp))
    (fun l i => w360443 c (dep l) (z l : WittVector p A) (ν l i))
    (fun l i => w336014 (p := p) hc.zero
      (F.w901464 (F.mono (fun _ _ => trivial) (g.mem l i))) _ _)
    (fun l i hi => w693599 (p := p) hc.zero (fun s => ?_) _ _) g.le
  have := (F.v663963 (shift p D)).v027533 w877300 (g.mem l i) (s + 1)
  rw [← Pi.single_smul, smul_eq_mul] at this
  refine F.mono ?_ this
  rintro w ⟨s', hs', rfl⟩
  exact hs'.v660036 ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi).trans
    (Nat.le_mul_of_pos_left _ s.succ_pos)) D

end w357961.w560388.w846893.w458571
