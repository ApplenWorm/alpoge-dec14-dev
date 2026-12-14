module
public import P.M16449
import P.M39996
import P.M87873
import P.M19127

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)

private theorem w427138 (τ : S.v319415.v001272) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (w913560.v860484.w457222 (τ.ok ⟨0, hm⟩).2.1).2 dist_nonneg).trans (τ.w197232 ⟨0, hm⟩)

private theorem w826745 (τ : S.v319415.v001272) : 0 ≤ τ.bound := by
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  · simp [w678855.v001272.bound, hm]
  · exact mul_nonneg (by positivity) (w427138 S τ hm)

private theorem w758381 (τ : S.v319415.v001272) :
    ∃ (g : w675311) (I : Fin τ.m → ℕ → Finset v642603) (n : Fin τ.m → S.w703009),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.w768461 (τ.u k) (n k) ∧
        S.v749107 (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ v928440 (τ.u k i), ∀ h ∈ w006465 (w253013 (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  let Γ : Fin τ.m → ℕ → Subgroup w354531 := fun k i =>
    (w006465 (w253013 (I k i))).map (MulAut.conj (g i)).toMonoidHom
  choose n w236842 w167635 hn using fun k => S.w283330 (τ.ok k) (Γ k) (τ.pt k) fun h hh => by
    refine fix k h ?_
    rw [hH k]
    intro i ω m hm
    obtain ⟨x, hx, e⟩ := Subgroup.mem_map.1 (hh i)
    have : (g i)⁻¹ * h i * g i = x := by
      rw [← e]
      simp [mul_assoc]
    rw [this]
    exact w359708.w947243.1 (hx ω) m hm
  exact ⟨g, I, n, hI, fun k => ⟨w236842 k, w167635 k,
    fun i ℓ hℓ h hh => hn k i ℓ hℓ _ (Subgroup.mem_map.2 ⟨h, hh, rfl⟩)⟩⟩

private theorem w973237 {a c : ℕ → ℕ} (hc : R.v860484 (w220534 c)) (h : ∀ i, a i ≤ c i) :
    R.v860484 (w220534 a) := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, hC.mono fun i hi => le_trans (by simpa using h i) hi⟩

private theorem w818850 (e : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, r ≤ e * S.lam i → r ≤ R.J i ^ (1 / 2 : ℝ) := by
  filter_upwards [S.w506348, R.w953660 (|e| + 1) (show (1 / 20 : ℝ) < 1 / 2 by norm_num) one_pos]
    with i hs hr r h
  have w513829 : 0 ≤ R.J i ^ (1 / 20 : ℝ) := Real.rpow_nonneg (by linarith [hs.2.1]) _
  have := mul_le_mul_of_nonneg_left hs.2.2 (abs_nonneg e)
  nlinarith [le_abs_self e, hs.1]

theorem w587409 (τ : S.v319415.v001272) : ∃ ν : ℕ → v746865.v001272 S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.v208099 y x.1 → Tendsto (fun i => S.d.w664959 (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.w464261 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧
      w904492.w327685 (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ w903466.w225675 (y i).w219048 ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.w664959 (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  classical
  obtain ⟨g, I, n, hI, hn⟩ := w758381 S τ
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstance
    have e : ∀ y, S.d.w664959 (v746865.v001272.triv S.A) y = S.d.D y := fun y => by
      simp [v622112.w664959, v746865.v001272.triv]
    have w925073 : ∀ x, τ.w464261 x = 0 := fun x => by simp [w678855.v001272.w464261]
    have w884553 : τ.bound = 0 := by simp [w678855.v001272.bound, hm]
    refine ⟨fun _ => v746865.v001272.triv S.A, fun i ℓ hℓ => absurd hℓ (Finset.notMem_empty _),
      fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
    · simpa [e, w925073] using (w668408.w809363 rep.1).1
    · filter_upwards [S.w627796, h] with i hs hi
      rw [e, w884553, zero_mul, zero_add]
      nlinarith [S.d.w285291 hi.1]
  choose ν w246440 hsupp w443335 hsum using fun i =>
    w088337 hm (fun k => τ.u k i) (fun k => n k i) fun k ℓ => (hn k).1.1 i ℓ
  have w073250 : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
    have w038678 : ∀ k k' : Fin τ.m, ∀ᶠ i in (R.U : Filter ℕ), k ≠ k' →
        Nat.Coprime (τ.u k i) (τ.u k' i) := fun k k' => by
        by_cases e : k = k'
        · exact .of_forall fun _ h' => absurd e h'
        · exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (τ.u k' i) from τ.w821279 e).mono
            fun _ hi _ => hi
    filter_upwards [Filter.eventually_all.2 fun k => Filter.eventually_all.2 (w038678 k)]
      with i hi k k' e
    exact hi k k' e
  refine ⟨ν, fun i ℓ hℓ => ⟨w246440 i ℓ, Nat.dvd_of_mem_primeFactors (v728558.1 (hsupp i ℓ hℓ))⟩,
    fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
  ·
    have w038678 : ∀ k, Tendsto
        (fun i => (∑ ℓ ∈ v928440 (τ.u k i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n k i ℓ)) /
          ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
        (𝓝 ((v921748.fin (τ.u k)).depth R * S.v319415.w427330 _ x (τ.pt k))) := fun k => by
      rw [← (hn k).2.1]
      exact S.w010153 (τ.ok k) rep (hn k).1
    have lim := (w668408.w809363 rep.1).1.sub (tendsto_finsetSum Finset.univ fun k _ => w038678 k)
    unfold w678855.v001272.w464261
    refine lim.congr' (w073250.mono fun i hi => ?_)
    have split := hsum i hi (fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p)
    dsimp only
    unfold v622112.w664959
    rw [split, sub_div, Finset.sum_div]
  ·
    have w197232 := w427138 S τ hm
    have hK : 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| := by positivity
    obtain ⟨η, hη, w705177⟩ : ∃ η : ℝ, 0 < η ∧ η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c|) ≤ ε / 2 := by
      refine ⟨ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1), by positivity, ?_⟩
      have := div_mul_cancel₀ (ε / 2) (show 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1 ≠ 0 by linarith)
      nlinarith [show 0 < ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1) by positivity]
    have sizes : ∀ᶠ i in (R.U : Filter ℕ), ∀ k,
        ∑ ℓ ∈ v928440 (τ.u k i), dist (n k i ℓ) v887503.o * Real.log ℓ ≤
          (τ.𝔞 + η) * (S.lam i * R.J i) :=
      Filter.eventually_all.2 fun k => S.w044953 (τ.ok k) (hn k).1
        (by rw [(hn k).2.1]; exact lt_of_le_of_lt (τ.w197232 k) (by linarith))
    filter_upwards [sizes, h, S.w506348, S.w627796,
      S.w321100 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m) (a := τ.𝔞 + η) (ε := ε / 2)
        (mul_nonneg S.hA.nonneg (by positivity)) (by positivity) (by linarith) (by linarith)]
      with i w240261 hi w890153 hs w032394
    have fix : ∀ ℓ ∈ (ν i).supp, ∀ h ∈ w006465 (w253013 (I (w246440 i ℓ) i)),
        (g i * h * (g i)⁻¹) • (ν i).n ℓ = (ν i).n ℓ := fun ℓ hℓ h hh => by
      rw [w443335 i ℓ]
      exact (hn _).2.2 i ℓ (hsupp i ℓ hℓ) h hh
    have size : ∀ k, ∑ ℓ ∈ (ν i).supp with w246440 i ℓ = k, dist ((ν i).n ℓ) v887503.o * Real.log ℓ ≤
        (τ.𝔞 + η) * (S.lam i * R.J i) := fun k => by
      calc _ = ∑ ℓ ∈ (ν i).supp with w246440 i ℓ = k, dist (n k i ℓ) v887503.o * Real.log ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ => by rw [w443335 i ℓ, (Finset.mem_filter.1 hℓ).2]
        _ ≤ ∑ ℓ ∈ v928440 (τ.u k i), dist (n k i ℓ) v887503.o * Real.log ℓ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2 ▸ hsupp i ℓ (Finset.mem_filter.1 hℓ).1)
              fun ℓ _ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
        _ ≤ _ := w240261 k
    have law := S.hA.w965551 τ.m (fun k => I k i) (g i) (ν i) (w246440 i)
      ((τ.𝔞 + η) * (S.lam i * R.J i)) (hI i) fix size (y i) (ρ i) hi.1 hi.2.1
    have err := w032394 (ρ i) (Nat.cast_nonneg _) hi.2.2.1
    have w308795 : 0 ≤ (S.lam i : ℝ) * R.J i := mul_nonneg (Nat.cast_nonneg _) (by linarith [w890153.2.1])
    have t1 := mul_le_mul_of_nonneg_left hi.2.2.2
      (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) by positivity)
    have t2 : η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) ≤ ε / 2 :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)) hη.le) w705177
    have w823203 := mul_le_mul_of_nonneg_right t2 hs.le
    have w748634 : 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) * (c * S.lam i) =
        τ.bound * c * ((S.lam i : ℝ) ^ 2 * R.J i) +
          η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
      simp only [w678855.v001272.bound]
      ring
    nlinarith

theorem w833695 (τ : S.v319415.v001272) (x : S.X) : -S.D x + τ.w464261 x ≤ τ.bound * w225675 x := by
  obtain ⟨ν, -, lim, le⟩ := S.w587409 τ
  have hb := w826745 S τ
  have bdd : ∀ (A : ℝ≥0) (x : S.X), x ∈ S.v832321 A → -S.D x + τ.w464261 x ≤ τ.bound * w225675 x := by
    intro A x hx
    obtain ⟨y, rep, ht, w501155⟩ := S.w761981 hx
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hδ : 0 < η / (τ.bound + 1) := by positivity
    have hc : w225675 x < w225675 x + η / (τ.bound + 1) := lt_add_of_pos_right _ hδ
    have ev := le y (fun i => ⌈(A : ℝ) * S.lam i⌉₊) (w225675 x + η / (τ.bound + 1))
      (η / (τ.bound + 1)) hδ (by
      filter_upwards [S.w818850 (A + 1), S.w877372 (v208099.w795797 rep).2.1 hc, S.w506348]
        with i hr hn hs
      refine ⟨rep.1.fin i, w501155 i, hr _ ?_, hn⟩
      have := Nat.ceil_lt_add_one (show 0 ≤ (A : ℝ) * S.lam i by positivity)
      nlinarith [hs.1])
    have lim' := le_of_tendsto (lim x y rep).neg (by
      filter_upwards [ev, S.w627796] with i hi hs
      rw [← neg_div, div_le_iff₀ hs]
      exact hi)
    have e : τ.bound * (η / (τ.bound + 1)) + η / (τ.bound + 1) = η := by
      field_simp
    rw [ht] at lim'
    nlinarith
  have cont : Continuous τ.w464261 := by
    unfold w678855.v001272.w464261
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    have L := S.w727006 (τ.ok a)
    refine (LipschitzWith.of_dist_le' (K := dist (τ.pt a) ((S.v485645 _).ν 0))
      fun x z => ?_).continuous
    have h1 := L.w200129 x z (τ.pt a) ((S.v485645 _).ν 0)
    have h2 := L.w200129 z x (τ.pt a) ((S.v485645 _).ν 0)
    rw [L.w462505, L.w462505] at h1 h2
    change dist ((S.v485645 (v921748.fin (τ.u a))).w427330 x (τ.pt a))
      ((S.v485645 (v921748.fin (τ.u a))).w427330 z (τ.pt a)) ≤ _
    rw [Real.dist_eq, abs_le]
    rw [dist_comm z x] at h2
    constructor <;> linarith
  have key : ∀ a : ℝ≥0, -S.D x + τ.w464261 x ≤
      τ.bound * w225675 x + (τ.w464261 x - τ.w464261 (S.v311397 a x)) := fun a => by
    have := bdd _ _ (show S.v311397 a x ∈ S.v832321 (2 * a) from S.w396231 a x.1 x.2)
    nlinarith [S.w092833 a x, mul_le_mul_of_nonneg_left (S.w445673 a x) hb]
  have w831555 : Tendsto (fun a : ℝ≥0 => τ.bound * w225675 x + (τ.w464261 x - τ.w464261 (S.v311397 a x))) atTop
      (𝓝 (τ.bound * w225675 x)) := by
    have := (tendsto_const_nhds (x := τ.bound * w225675 x)).add
      ((tendsto_const_nhds (x := τ.w464261 x)).sub ((cont.tendsto x).comp (S.w477780 x)))
    rw [sub_self, add_zero] at this
    exact this
  exact ge_of_tendsto w831555 (.of_forall key)

theorem v463399 {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.v860484 (w220534 c)) : ∀ (τ : S.v319415.v001272) (A₀ A₁ : ℝ≥0) (z₀ z₁ w174531 y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.v832321 A₀ → z₁ ∈ S.v832321 A₀ → w174531 ∈ S.v832321 A₀ → y ∈ S.v832321 A₁ →
    -S.D y + τ.w464261 y + S.w118274 a y z₀ + S.w118274 b y z₁ + S.w118274 c y w174531 + S.w992900 a c y z₀ ≤
      (v921748.fin c).depth R * (w225675 y * (S.w744042 z₀ z₁ w174531 + w225675 y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.w464261 z₀) + (S.D z₁ - τ.w464261 z₁) + (S.D w174531 - τ.w464261 w174531)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ w174531 y hcop h₀ h₁ hi hy
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have ha : R.v860484 (w220534 a) := w973237 hc fun i => (hac i).2
  have hb : R.v860484 (w220534 b) := w973237 hc fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  have w700477 := w826745 S τ
  obtain ⟨ν, hsupp, lim, le⟩ := S.w587409 τ
  obtain ⟨w₀, r₀, e₀, l₀⟩ := S.w761981 h₀
  obtain ⟨w₁, r₁, e₁, l₁⟩ := S.w761981 h₁
  obtain ⟨wi, w344810, w070244, li⟩ := S.w761981 hi
  obtain ⟨v, w830936, ev, lv⟩ := S.w761981 hy
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  choose h' w861866 w980239 w805804 bound using fun i =>
    w913724 S.hA.w621439 (h i) (le_max_left 1 _) (le_max_left 1 _)
      (z₀ := w₀ i) (z₁ := w₁ i) (w174531 := wi i) (y := v i) (ρ₀ := ρ₀ i) (ρ₁ := ρ₁ i)
      (fun k => by fin_cases k; exacts [r₀.1.fin i, r₁.1.fin i, w344810.1.fin i, w830936.1.fin i])
      (fun k => by
        fin_cases k
        exacts [w904492.w327685.mono (l₀ i) (le_max_right _ _),
          w904492.w327685.mono (l₁ i) (le_max_right _ _),
          w904492.w327685.mono (li i) (le_max_right _ _), w904492.w327685.mono (lv i) (le_max_right _ _)]) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp,
      ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [Filter.eventually_all.2 hcop] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := hsupp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hk (hi k)) hd)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (v i) (ρ₁ i) ∧ w904492.w327685 (w₀ i) (ρ₀ i) ∧
      (ρ₁ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i ∧ (ρ₀ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i := by
    filter_upwards [S.w877372 (S.w605332 A₁)
        (show (A₁ : ℝ) < A₀ + A₁ + 1 by linarith [A₀.coe_nonneg]),
      S.w877372 (S.w605332 A₀) (show (A₀ : ℝ) < A₀ + A₁ + 1 by linarith [A₁.coe_nonneg])]
      with i h1 h2
    exact ⟨w904492.w327685.mono (lv i) (le_max_right _ _), w904492.w327685.mono (l₀ i) (le_max_right _ _),
      h1, h2⟩
  have sF : Tendsto (fun i => (-S.d.w664959 (ν i) (v i) + S.A.w464261 (a i) (v i) (w₀ i) +
      S.A.w464261 (b i) (v i) (w₁ i) + S.A.w464261 (c i) (v i) (wi i) +
      S.d.w731718 (v i) (w₀ i) (ρ₁ i) (ρ₀ i) (c i / a i)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (-(S.ht v - τ.w464261 y) + S.w118274 a y z₀ + S.w118274 b y z₁ +
        S.w118274 c y w174531 + S.w992900 a c y z₀)) :=
    (((((lim y v w830936).neg.add (S.w495121 ha w830936 r₀)).add (S.w495121 hb w830936 r₁)).add
      (S.w495121 hc w830936 w344810)).add (S.w608618 hac hc w830936 r₀ hρ)).congr fun i => by ring
  have inner : Tendsto (fun i => w903466.w225675 (v i).w219048 / S.lam i *
      (w903466.w225675 (S.w881442 (w₀ i) (w₁ i) (wi i)) / S.lam i + w903466.w225675 (v i) / S.lam i) +
      9 * ((ρ₁ i : ℝ) / S.lam i) ^ 2) (R.U : Filter ℕ)
      (𝓝 (w225675 y * (S.w744042 z₀ z₁ w174531 + w225675 y) + 9 * (A₁ : ℝ) ^ 2)) :=
    ((v208099.w795797 w830936).2.1.mul ((S.w707216 r₀ r₁ w344810).add (v208099.w795797 w830936).1)).add
      (((S.w605332 A₁).pow 2).const_mul 9)
  have w601798 : Tendsto (fun i => (Real.log (c i) * (w903466.w225675 (v i).w219048 *
      (w903466.w225675 (S.w881442 (w₀ i) (w₁ i) (wi i)) + w903466.w225675 (v i)) + 9 * (ρ₁ i : ℝ) ^ 2) +
      (S.d.w664959 (ν i) (w₀ i) + S.d.w664959 (ν i) (w₁ i) + S.d.w664959 (ν i) (wi i))) /
      ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((v921748.fin c).depth R * (w225675 y * (S.w744042 z₀ z₁ w174531 + w225675 y) + 9 * (A₁ : ℝ) ^ 2) +
        ((S.ht w₀ - τ.w464261 z₀) + (S.ht w₁ - τ.w464261 z₁) + (S.ht wi - τ.w464261 w174531)))) := by
    refine (((w913560.v860484.w457222 hc).1.mul inner).add
      (((lim z₀ w₀ r₀).add (lim z₁ w₁ r₁)).add (lim w174531 wi w344810))).congr' ?_
    filter_upwards [S.w506348] with i hs
    have : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have : R.J i ≠ 0 := by linarith [hs.2.1]
    field_simp
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K := 3 * (A₀ : ℝ) + A₁
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨δ, hδ, w615710⟩ : ∃ δ : ℝ, 0 < δ ∧ τ.bound * δ ≤ η / 4 := by
    refine ⟨η / 4 / (τ.bound + 1), by positivity, ?_⟩
    have := div_mul_cancel₀ (η / 4) (show τ.bound + 1 ≠ 0 by linarith)
    nlinarith [show 0 < η / 4 / (τ.bound + 1) by positivity]
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) ≤ (K + δ) * S.lam i :=
    S.w877372 ((((S.w605332 A₀).const_mul 3).add (S.w605332 A₁)).congr fun i => by
      simp only [ρ₀, ρ₁]
      push_cast
      ring) (by linarith)
  have w730869 := le h' (fun i => 3 * ρ₀ i + ρ₁ i) (K + δ) (η / 4) (by positivity) (by
    filter_upwards [range, S.w818850 (K + δ)] with i hr w513829
    exact ⟨w861866 i, w980239 i, w513829 _ hr, (w805804 i).trans hr⟩)
  have lim' := le_of_tendsto_of_tendsto sF
      ((w601798.add_const (τ.bound * (K + δ) + η / 4)).add_const (η / 4)) (by
    filter_upwards [off, w730869, S.w633177 (C := S.c₀) (e := K + δ) S.hA.nonneg
        (show 0 < η / 4 by positivity), range, S.w627796]
      with i ho he hE hr hs
    have key := bound i ho
    have err := hE _ (Nat.cast_nonneg _) hr
    rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
    refine le_trans key ?_
    unfold v232698.w881442
    linarith)
  rw [ev, e₀, e₁, w070244] at lim'
  nlinarith [mul_nonneg w700477 hK0]

end v232698

end w357961.w075803
