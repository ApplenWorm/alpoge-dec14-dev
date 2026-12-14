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
  have w208888 : ∀ a, ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) +
      ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) - ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ) ≤
      ∑ ℓ ∈ s a, Real.log ℓ * A.v345744 ℓ y z := fun a => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hb := d.w456809 one_pos w971534 w001209 my w646542 ℓ (n a ℓ) (hn a ℓ)
    have hl : 0 ≤ Real.log (ℓ : ℕ) := Real.log_natCast_nonneg _
    nlinarith
  have w821279 : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint s := fun a _ a' _ h => hs h
  have tot := (d.w729384 one_pos w971534 w001209 my w646542).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (v746865.w643934 ℓ y z)
  rw [Finset.sum_biUnion w821279] at tot
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => w208888 a
  simp only [v622112.w354763]
  linarith

namespace w075803

def v921748.w473136 : v921748 → ℕ → Finset Nat.Primes
  | .fin u, i => v232698.v928440 (u i)
  | .inf _, _ => ∅
def v921748.w102181 : v921748 → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem v921748.w712102.w138855 {R : w913560} : ∀ {𝔭 𝔮 : v921748}, 𝔭.w712102 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.w473136 i) (𝔮.w473136 i)
  | .fin _, .fin _, hd => hd.mono fun i hi => by
      simp only [v921748.w473136]
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      exact Finset.disjoint_left.1 (Nat.Coprime.disjoint_primeFactors hi) (v232698.v728124.1 h1)
        (v232698.v728124.1 h2)
  | .fin _, .inf _, _ => .of_forall fun _ => by simp [v921748.w473136]
  | .inf _, _, _ => .of_forall fun _ => by simp [v921748.w473136]

namespace v232698
variable {R : w913560} (S : v232698 R)

theorem w094855 : ∀ {𝔭 : v921748}, 𝔭.v364617 R → ∀ p : (S.v485645 𝔭).B, ∃ n : S.w703009,
    (∀ i ℓ, (S.A.pl ℓ).w907786 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.v208099 y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.w473136 i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.w102181 * (𝔭.depth R * (S.v485645 𝔭).w427330 x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.w797018 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    simpa [v921748.w102181, v921748.w473136] using S.w885069 h ((S.w797018 h).w949475 x y n hy hn)
  | .inf _, _, _ => ⟨fun _ ℓ => (S.A.pl ℓ).v885041 0, fun _ ℓ => ((S.A.pl ℓ).w453492 0 0).2.1,
      fun _ _ _ => by simp [v921748.w102181, v921748.w473136]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem w718054 (hy : S.v208099 y x.1) (hy' : S.v208099 y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, w904492.w327685 (y i) (c * S.lam i)) (w318804 : ∀ i, w904492.w327685 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.w354763 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have low : ∀ᶠ i in (R.U : Filter ℕ),
      -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) ≤ E i / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hE, S.w681733] with i hi ⟨hl, w513829⟩
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hr : (1 : ℝ) ≤ ((c * S.lam i : ℕ) : ℝ) := by push_cast; nlinarith
    have box := S.hA.box (y i) (y' i) 1 _ one_pos hr (hy.1.fin i) (hy'.1.fin i)
      (w438137.2 (int i)) (w438137.2 (w318804 i))
    push_cast at box hr
    rw [div_one] at box
    have w463900 : Real.log (2 * (c * S.lam i)) ≤ 2 * (c * S.lam i) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have c0 := S.hA.nonneg
    have bound : -(2 * S.c₀ * (c * S.lam i) ^ 2) ≤ E i := by
      nlinarith [mul_le_mul_of_nonneg_left w463900
        (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ c * S.lam i))]
    have pos : 0 < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (pow_pos (by linarith) 2) (by linarith)
    rw [le_div_iff₀ pos]
    have : -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) * ((S.lam i : ℝ) ^ 2 * R.J i) =
        -(2 * S.c₀ * (c * S.lam i) ^ 2) := by field_simp
    linarith
  have zero : Tendsto (fun i => -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (((R.w513829.mono_left R.hU).inv_tendsto_atTop).const_mul (2 * S.c₀ * (c : ℝ) ^ 2)).neg
  exact le_of_tendsto_of_tendsto zero he low

theorem w734442 {𝔭 : v921748} (h : 𝔭.v364617 R) {u} (hu : 𝔭 = .inf u) (p : (S.v485645 𝔭).B)
    (hy : S.v208099 y x.1) (hy' : S.v208099 y' z.1)
    (int : ∀ i, w904492.w327685 (y i) (c * S.lam i)) (w318804 : ∀ i, w904492.w327685 (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.w354763 (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.v485645 𝔭).w427330 x p + (S.v485645 𝔭).w427330 z p - (S.v485645 𝔭).w427330 (x ⊞ z) p) ≤ e := by
  subst hu
  have w383873 : 0 < (v921748.inf u).depth R := h.2.2 u rfl
  have lim := S.w521302 h w383873 he
  have w938749 : (S.v485645 (.inf u)).w427330 x p + (S.v485645 (.inf u)).w427330 z p -
      (S.v485645 (.inf u)).w427330 (x ⊞ z) p ≤ e / (v921748.inf u).depth R := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ev := lim.eventually (gt_mem_nhds (lt_add_of_pos_right (e / (v921748.inf u).depth R) hε))
    have hb := (S.w894015 h).col x z y y' c (e / (v921748.inf u).depth R + ε) hy hy' ?_ p
    · linarith
    filter_upwards [hE, ev, h.v492260, S.w681733] with i hi w000881 w463900 hs
    refine ⟨int i, w318804 i, hi.trans ?_⟩
    have pos : 0 < (S.lam i : ℝ) ^ 2 * Real.log ((v921748.inf u).u i) :=
      mul_pos (pow_pos (by linarith [hs.1]) 2) w463900
    exact ((div_lt_iff₀ pos).1 w000881).le
  calc _ ≤ (v921748.inf u).depth R * (e / (v921748.inf u).depth R) := mul_le_mul_of_nonneg_left w938749 w383873.le
    _ = e := by field_simp

theorem w885668 {ι : Type} [Fintype ι] {𝔭 : ι → v921748} (hd : Pairwise fun a a' => (𝔭 a).w712102 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).w102181 * f a := by
  classical
  by_cases hex : ∃ a₀ u₀, 𝔭 a₀ = .inf u₀
  ·
    obtain ⟨a₀, u₀, h₀'⟩ := hex
    have pt : ∀ a, f a ≤ (𝔭 a).w102181 * f a + if a = a₀ then e else 0 := fun a => by
      split_ifs with ha
      · rw [ha, h₀']
        simp only [v921748.w102181, zero_mul, zero_add]
        exact h₁ a₀ u₀ h₀'
      · have hd' : (𝔭 a).w712102 R (𝔭 a₀) := hd ha
        rw [h₀'] at hd'
        cases hp : 𝔭 a with
        | fin u => simp [v921748.w102181]
        | inf u =>
          rw [hp] at hd'
          exact (hd' : False).elim
    calc ∑ a, f a ≤ ∑ a, ((𝔭 a).w102181 * f a + if a = a₀ then e else 0) :=
          Finset.sum_le_sum fun a _ => pt a
      _ = e + ∑ a, (𝔭 a).w102181 * f a := by simp [Finset.sum_add_distrib, add_comm]
  ·
    push Not at hex
    have one : ∀ a, (𝔭 a).w102181 = 1 := fun a => by
      cases hp : 𝔭 a with
      | fin u => rfl
      | inf u => exact (hex a u hp).elim
    simp only [one, one_mul]
    linarith

variable {ι : Type} [Fintype ι] {𝔭 : ι → v921748} (h : ∀ a, (𝔭 a).v364617 R)
  (hd : Pairwise fun a a' => (𝔭 a).w712102 R (𝔭 a')) (p : ∀ a, (S.v485645 (𝔭 a)).B)
include h hd

theorem w172207 {a₀ : ℝ≥0} (hx : x ∈ S.v832321 a₀) (hz : z ∈ S.v832321 a₀) :
    ∑ a, (𝔭 a).depth R * ((S.v485645 _).w427330 x (p a) + (S.v485645 _).w427330 z (p a) - (S.v485645 _).w427330 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  classical
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℕ, a₀ ≤ c ∧ 1 ≤ c :=
    ⟨⌈a₀⌉₊ + 1, (Nat.le_ceil a₀).trans (by exact_mod_cast Nat.le_succ _), Nat.le_add_left _ _⟩
  obtain ⟨y, hy, w722735, w761905⟩ := S.w184833 hx hc
  obtain ⟨y', hy', w197122, w367603⟩ := S.w184833 hz hc
  have hb : S.v208099 (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (v232698.v208099.box hy hy').1
  choose n w143865 w264281 using fun a => S.w094855 (h a) (p a)
  let G : ι → (ℕ → S.A.M.F) → ℕ → ℝ := fun a w i =>
    ∑ ℓ ∈ (𝔭 a).w473136 i, Real.log ℓ * (S.A.pl ℓ).b (w i) (n a i ℓ)
  let E : ℕ → ℝ := fun i => S.d.D (y i) + S.d.D (y' i) - S.d.D (y i ⊞₂ y' i) -
    ∑ a, (G a y i + G a y' i - G a (fun j => y j ⊞₂ y' j) i)
  have hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.w354763 (y i) (y' i) ≤ E i := by
    have w821279 : ∀ᶠ i in (R.U : Filter ℕ), ∀ a a', a ≠ a' →
        Disjoint ((𝔭 a).w473136 i) ((𝔭 a').w473136 i) := by
      simp only [Filter.eventually_all]
      intro a a' w824370
      exact (hd w824370).w138855
    filter_upwards [w821279] with i hi
    exact S.d.w233273 hi (fun a => n a i) (fun a => w143865 a i) (hy.1.fin i) (hy'.1.fin i)
      (w761905 i) (w367603 i)
  let f : ι → ℝ := fun a => (𝔭 a).depth R *
    ((S.v485645 _).w427330 x (p a) + (S.v485645 _).w427330 z (p a) - (S.v485645 _).w427330 (x ⊞ z) (p a))
  have lim : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.ht y + S.ht y' - S.ht (fun i => y i ⊞₂ y' i) - ∑ a, (𝔭 a).w102181 * f a)) := by
    have t1 := (v232698.w668408.w809363 hy.1).1
    have t2 := (v232698.w668408.w809363 hy'.1).1
    have w823203 := (v232698.w668408.w809363 hb.1).1
    have w684822 := tendsto_finsetSum (M := ℝ) Finset.univ fun a (_ : a ∈ Finset.univ) =>
      ((w264281 a x y hy).add (w264281 a z y' hy')).sub (w264281 a (x ⊞ z) _ hb)
    convert ((t1.add t2).sub w823203).sub w684822 using 2
    · simp only [E, G, sub_div, add_div, Finset.sum_div]
    · congr 1
      exact Finset.sum_congr rfl fun a _ => by simp only [f]; ring
  have e0 := w718054 hy hy' hc1 w761905 w367603 hE lim
  have real := fun a u (hu : 𝔭 a = .inf u) =>
    w734442 (h a) hu (p a) hy hy' w761905 w367603 hE lim
  have tot := w885668 hd f e0 real
  have least := S.w579976 hb
  rw [w722735, w197122] at tot
  have key : ∑ a, f a ≤ S.D x + S.D z - S.D (x ⊞ z) := by linarith
  exact key

theorem w556957 (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.v485645 _).w427330 x (p a) + (S.v485645 _).w427330 z (p a) - (S.v485645 _).w427330 (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have w040329 := S.w477780 x
  have w684624 := S.w477780 z
  have w559248 : Tendsto (fun t => S.v311397 t x ⊞ S.v311397 t z) atTop (𝓝 (x ⊞ z)) :=
    (w593988.w327532.tendsto (x, z)).comp (f := fun t : ℝ≥0 => (S.v311397 t x, S.v311397 t z))
      (w040329.prodMk_nhds w684624)
  have lim : Tendsto (fun t => ∑ a, (𝔭 a).depth R * ((S.v485645 _).w427330 (S.v311397 t x) (p a) +
      (S.v485645 _).w427330 (S.v311397 t z) (p a) - (S.v485645 _).w427330 (S.v311397 t x ⊞ S.v311397 t z) (p a))) atTop
      (𝓝 (∑ a, (𝔭 a).depth R * ((S.v485645 _).w427330 x (p a) + (S.v485645 _).w427330 z (p a) -
        (S.v485645 _).w427330 (x ⊞ z) (p a)))) :=
    tendsto_finsetSum _ fun a _ => ((((S.w727006 (h a)).w645075 w040329 tendsto_const_nhds).add
      ((S.w727006 (h a)).w645075 w684624 tendsto_const_nhds)).sub
      ((S.w727006 (h a)).w645075 w559248 tendsto_const_nhds)).const_mul _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have w241212 := S.w518340 (x ⊞ z) (S.D (x ⊞ z) - ε) (by linarith)
  refine le_of_tendsto lim ((w559248.eventually w241212).mono fun t ht => ?_)
  have hb := w172207 h hd p (S.w669250 t x) (S.w669250 t z)
  have := S.w092833 t x
  have := S.w092833 t z
  linarith

end v232698
end w075803
end w357961
