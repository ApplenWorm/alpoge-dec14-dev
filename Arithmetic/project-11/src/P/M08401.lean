module

public import P.M08528
import P.M45441

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961
open w903466

theorem v622112.w233273 {A : v746865} (d : v622112 A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).w907786 (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w904492.w327685 y ρ) (hz : w904492.w327685 z ρ) :
    d.w354763 y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := w438137.2 hy
  have w646542 := w438137.2 hz
  have part := (d.w729384 one_pos w971534 w001209 my w646542).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (v746865.w643934 ℓ y z)
  rw [Finset.sum_biUnion fun a _ a' _ ne => hs ne] at part
  refine sub_le_sub_left (le_trans (Finset.sum_le_sum fun a _ => ?_) part) _
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  rw [← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [d.w456809 one_pos w971534 w001209 my w646542 ℓ (n a ℓ) (hn a ℓ)])
    (Real.log_natCast_nonneg _)

namespace w075803

def v921748.w473136 : v921748 → ℕ → Finset Nat.Primes
  | .fin u, i => v232698.v928440 (u i)
  | .inf _, _ => ∅
def v921748.w102181 : v921748 → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem v921748.w712102.w138855 {R : w913560} : ∀ {𝔭 𝔮 : v921748}, 𝔭.w712102 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.w473136 i) (𝔮.w473136 i)
  | .fin _, .fin _, h => Filter.Eventually.mono h fun _ hi => Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Finset.disjoint_left.1 hi.disjoint_primeFactors (v232698.v728124.1 h₁) (v232698.v728124.1 h₂)
  | .fin _, .inf _, _ => .of_forall fun _ => Finset.disjoint_empty_right _
  | .inf _, .fin _, _ => .of_forall fun _ => Finset.disjoint_empty_left _
  | .inf _, .inf _, h => h.elim

namespace v232698
variable {R : w913560} (S : v232698 R)

theorem w094855 : ∀ {𝔭 : v921748}, 𝔭.v364617 R → ∀ p : (S.v485645 𝔭).B, ∃ n : S.w703009,
    (∀ i ℓ, (S.A.pl ℓ).w907786 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.v208099 y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.w473136 i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.w102181 * (𝔭.depth R * (S.v485645 𝔭).w427330 x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.w797018 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    rw [v921748.w102181, one_mul]
    exact S.w885069 h ((S.w797018 h).w949475 x y n hy hn)
  | .inf u, _, p => ⟨fun _ _ => v887503.o, fun _ ℓ => (S.A.pl ℓ).w464316, fun x y _ => by simp [v921748.w473136, v921748.w102181]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem w718054 (hy : S.v208099 y x.1) (hy' : S.v208099 y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, w904492.w327685 (y i) (c * S.lam i)) (w318804 : ∀ i, w904492.w327685 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.w354763 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have small : Tendsto (fun i => -(2 * S.c₀ * c ^ 2) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop R.w508728
  refine le_of_tendsto_of_tendsto small he ?_
  filter_upwards [hE, S.w681733] with i hi ⟨h₁, h₂⟩
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hρ : (1 : ℝ) ≤ (c * S.lam i : ℕ) := by push_cast; nlinarith
  have box := S.hA.box _ _ 1 _ one_pos hρ (hy.1.fin i) (hy'.1.fin i) (w438137.2 (int i))
    (w438137.2 (w318804 i))
  push_cast at box hρ
  have log : Real.log (2 * (c * S.lam i) / 1) ≤ 2 * (c * S.lam i) := by
    rw [div_one]; exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w194281 := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (zero_le_one.trans hρ))
  rw [← mul_div_mul_left _ (R.J i) (by positivity : (S.lam i : ℝ) ^ 2 ≠ 0)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem w734442 {𝔭 : v921748} (h : 𝔭.v364617 R) {u} (hu : 𝔭 = .inf u) (p : (S.v485645 𝔭).B)
    (hy : S.v208099 y x.1) (hy' : S.v208099 y' z.1)
    (int : ∀ i, w904492.w327685 (y i) (c * S.lam i)) (w318804 : ∀ i, w904492.w327685 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.w354763 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.v485645 𝔭).w427330 x p + (S.v485645 𝔭).w427330 z p - (S.v485645 𝔭).w427330 (x ⊞ z) p) ≤ e := by
  have hd := h.2.2 u hu
  rw [← le_div_iff₀' hd]
  refine le_of_forall_gt_imp_ge_of_dense fun e' w681963 => ?_
  have ev := (S.w521302 h hd he).eventually_lt_const w681963
  subst hu
  have col := (S.w894015 h).col x z y y' c e' hy hy' ?_ p
  · linarith
  filter_upwards [hE, ev, h.v492260, S.w681733] with i hi lt pos ⟨h₁, _⟩
  exact ⟨int i, w318804 i, hi.trans ((div_lt_iff₀ (by positivity)).1 lt).le⟩

theorem w885668 {ι : Type} [Fintype ι] {𝔭 : ι → v921748} (hd : Pairwise fun a a' => (𝔭 a).w712102 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).w102181 * f a := by
  rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  by_cases real : ∃ a u, 𝔭 a = .inf u
  · obtain ⟨a, u, ha⟩ := real
    rw [Finset.sum_eq_single a (fun a' _ ne => ?_) (by simp), ha, v921748.w102181, zero_mul, sub_zero]
    · exact h₁ a u ha
    have : (𝔭 a').w712102 R (𝔭 a) := hd ne
    rw [ha] at this
    cases e' : 𝔭 a' with
    | fin _ => rw [v921748.w102181, one_mul, sub_self]
    | inf _ => rw [e'] at this; exact this.elim
  · refine (Finset.sum_eq_zero fun a _ => ?_).trans_le h₀
    cases e' : 𝔭 a with
    | fin _ => rw [v921748.w102181, one_mul, sub_self]
    | inf u => exact absurd ⟨a, u, e'⟩ real

variable {ι : Type} [Fintype ι] {𝔭 : ι → v921748} (h : ∀ a, (𝔭 a).v364617 R)
  (hd : Pairwise fun a a' => (𝔭 a).w712102 R (𝔭 a')) (p : ∀ a, (S.v485645 (𝔭 a)).B)
include h hd

theorem w172207 {a₀ : ℝ≥0} (hx : x ∈ S.v832321 a₀) (hz : z ∈ S.v832321 a₀) :
    ∑ a, (𝔭 a).depth R * ((S.v485645 _).w427330 x (p a) + (S.v485645 _).w427330 z (p a) - (S.v485645 _).w427330 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have hc : a₀ ≤ (⌈a₀⌉₊ + 1 : ℕ) := (Nat.le_ceil a₀).trans (Nat.cast_le.2 (Nat.le_succ _))
  obtain ⟨y, hy, ht, int⟩ := w184833 hx hc
  obtain ⟨y', hy', ht', w318804⟩ := w184833 hz hc
  have hw : S.v208099 (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (hy.box hy').1
  choose n w907786 lim using fun a => S.w094855 (h a) (p a)
  have w821279 : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun a a' => Disjoint ((𝔭 a).w473136 i) ((𝔭 a').w473136 i) :=
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun ne => (hd ne).w138855
  have hE := w821279.mono fun i hi =>
    S.d.w233273 hi (fun a => n a i) (fun a => w907786 a i) (hy.1.fin i) (hy'.1.fin i) (int i) (w318804 i)
  have he := ((((w668408.w809363 hy.1).1.add (w668408.w809363 hy'.1).1).sub (w668408.w809363 hw.1).1).sub
    (tendsto_finsetSum Finset.univ fun a _ => ((lim a x y hy).add (lim a z y' hy')).sub (lim a _ _ hw)))
  simp only [← add_div, ← sub_div, ← Finset.sum_div, ← mul_add, ← mul_sub] at he
  have main := w885668 hd _ (w718054 hy hy' (Nat.le_add_left _ _) int w318804 hE he)
    fun a u ha => w734442 (h a) ha (p a) hy hy' int w318804 hE he
  linarith [S.w579976 hw]

theorem w556957 (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.v485645 _).w427330 x (p a) + (S.v485645 _).w427330 z (p a) - (S.v485645 _).w427330 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have box : Tendsto (fun A => S.v311397 A x ⊞ S.v311397 A z) atTop (𝓝 (x ⊞ z)) :=
    (w593988.w327532.tendsto (x, z)).comp (f := fun A => (S.v311397 A x, S.v311397 A z))
      ((S.w477780 x).prodMk_nhds (S.w477780 z))
  have lim := tendsto_finsetSum Finset.univ fun a _ =>
    ((((S.w727006 (h a)).w645075 (S.w477780 x) (tendsto_const_nhds (x := p a))).add
      ((S.w727006 (h a)).w645075 (S.w477780 z) (tendsto_const_nhds (x := p a)))).sub
      ((S.w727006 (h a)).w645075 box (tendsto_const_nhds (x := p a)))).const_mul ((𝔭 a).depth R)
  rw [le_sub_comm]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  rw [le_sub_comm]
  refine le_of_tendsto lim ?_
  filter_upwards [box.eventually (S.w518340 _ r hr)] with A hA
  linarith [w172207 h hd p (w669250 A x) (w669250 A z), S.w092833 A x, S.w092833 A z]

end v232698
end w075803
end w357961
