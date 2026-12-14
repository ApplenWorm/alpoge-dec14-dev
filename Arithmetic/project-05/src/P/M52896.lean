module

public import P.M53102
public import P.M53727
public import P.M12953

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace w357961
set_option warn.classDefReducibility false

def v642603.v046045 (n : v642603) (j : ℕ) : w656522 := Nat.pair (Nat.pair n.1 n.2) j
def v642603.v436608 (k : ℕ) (ω : v257026 w656522) (n : v642603) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.v046045 j) : ℕ) * 2 ^ (k - 1 - j)

namespace w226869
def w759130 (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem w026488 (k : ℕ) (ω : v257026 w656522) (n : v642603) :
    v642603.v436608 k ω n = w759130 k fun j => ω (n.v046045 j) := by
  rw [v642603.v436608, w759130, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Finset.sum_range_reflect,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁ : k - 1 - (k - 1 - j) = j := by omega
  have e₂ : k - 1 - j = j.rev := by rw [Fin.val_rev]; omega
  rw [e₁, e₂]
  rfl

theorem w583152 (k : ℕ) (ω : v257026 w656522) (n : v642603) : v642603.v436608 k ω n < 2 ^ k := by
  rw [w026488]; exact Fin.is_lt _
end w226869

theorem v642603.w519260 (k : ℕ) (ω : v257026 w656522) (n : v642603) :
    w855532.size n * v642603.v436608 k ω n / 2 ^ k < w855532.size n :=
  Nat.div_lt_of_lt_mul (by
    rw [mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left (w226869.w583152 k ω n) (Nat.pos_of_ne_zero (NeZero.ne _)))
def v642603.approx (k : ℕ) (ω : v257026 w656522) : v257026 v642603 := fun n => ⟨_, v642603.w519260 k ω n⟩
def v642603.v923614 (k : ℕ) (I : Finset v642603) : Finset w656522 := I.biUnion fun n => (Finset.range k).image n.v046045
def w142571.pull (k : ℕ) (x : w142571 v642603) : w142571 w656522 :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (v642603.approx k) (x t)

namespace w226869
open w932335
variable {I I' : Finset v642603} {J : Finset w656522} {k k' : ℕ}

theorem w724469 {n n' : v642603} {j j' : ℕ} (h : n.v046045 j = n'.v046045 j') : n = n' ∧ j = j' := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h₃, h₄⟩ := Nat.pair_eq_pair.1 h₁
  exact ⟨Prod.ext h₃ h₄, h₂⟩

theorem w394767 {b : w656522} : b ∈ v642603.v923614 k I ↔ ∃ n ∈ I, ∃ j < k, n.v046045 j = b := by
  simp [v642603.v923614]

theorem w633829 (hk : k ≤ k') (hI : I ⊆ I') : v642603.v923614 k I ⊆ v642603.v923614 k' I' := fun _ hb =>
  let ⟨n, hn, j, hj, e⟩ := w394767.1 hb
  w394767.2 ⟨n, hI hn, j, hj.trans_le hk, e⟩

theorem w148986 (w513829 : v642603.v923614 k I ⊆ J) : w253013 J ≤ Setoid.comap (v642603.approx k) (w253013 I) := by
  intro ω ω' e
  refine w359708.w947243.2 fun n hn => Fin.ext ?_
  have : v642603.v436608 k ω n = v642603.v436608 k ω' n := Finset.sum_congr rfl fun j hj => by
    rw [w359708.w947243.1 e _ (w513829 (w394767.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  simp only [v642603.approx, this]

def w631387 {N : Type} [w855532 N] [DecidableEq N] (J : Finset N) (p : v257026 N → Prop) : ℝ :=
  v780494 fun a : (n : J) → Fin (w855532.size (n : N)) => p (v973109 J a)

theorem w627800 (w513829 : v642603.v923614 k I ⊆ J) (p : v642603 → ℕ → Prop) :
    w631387 J (fun ω => ∀ n ∈ I, p n (v642603.v436608 k ω n)) = ∏ n ∈ I, v780494 fun d : Fin (2 ^ k) => p n d := by
  have mem : ∀ (n : I) (j : Fin k), (n : v642603).v046045 j ∈ J := fun n j => w513829 (w394767.2 ⟨n, n.2, j, j.2, rfl⟩)
  let e : I × Fin k → J := fun q => ⟨_, mem q.1 q.2⟩
  have inj : Function.Injective e := fun q q' h =>
    have := w724469 (congrArg Subtype.val h)
    Prod.ext (Subtype.ext this.1) (Fin.ext this.2)
  let f : (J → Fin 2) →+ (I → Fin k → Fin 2) := ⟨⟨fun a n j => a (e (n, j)), rfl⟩, fun _ _ => rfl⟩
  have surj : Function.Surjective f := fun u =>
    ⟨Function.extend e (fun q => u q.1 q.2) 0, funext₂ fun n j => inj.extend_apply (fun q => u q.1 q.2) 0 (n, j)⟩
  rw [← Finset.prod_coe_sort I]
  simp only [fun n : I => (w653800 (w759130 k) fun d => p n d).symm]
  rw [← w022257, ← w378202 f surj]
  refine w262259 fun a => ?_
  refine Subtype.forall'.trans (forall_congr' fun n => ?_)
  rw [w026488]
  have : (fun j : Fin k => v973109 J a ((n : v642603).v046045 j)) = f a n := funext fun j => dite_eq_left (mem n j)
  rw [this]

theorem w926773 {q m c : ℕ} (hm : 0 < m) (hc : c < q) : v780494 (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have key : ∀ a d : ℕ, ⌈(a / q : ℝ) * m⌉₊ ≤ d ↔ a ≤ q * d / m := fun a d => by
    rw [Nat.ceil_le, Nat.le_div_iff_mul_le hm, div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm q]
    norm_cast
  have le : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := Nat.ceil_mono (by gcongr; omega)
  have top : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m := (key _ _).2 (by rw [Nat.mul_div_cancel _ hm]; omega)
  rw [w005883, Fintype.card_fin, ← sub_div, ← Nat.cast_sub le, ← Nat.card_Ico]
  congr 2
  refine Finset.card_bij (fun d _ => (d : ℕ)) (fun d hd => ?_) (fun _ _ _ _ e => Fin.ext e) fun d hd => ?_
  · rw [Finset.mem_Ico, ← not_le, key, key, (Finset.mem_filter.1 hd).2]
    omega
  · have hd' := Finset.mem_Ico.1 hd
    refine ⟨⟨d, hd'.2.trans_le top⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← not_le, key, key] at hd'
    change q * d / m = c
    omega

theorem w849290 {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => v780494 fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have pow : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lim : ∀ a : ℕ, Tendsto (fun k : ℕ => (⌈(a / q : ℝ) * (2 ^ k : ℕ)⌉₊ : ℝ) / (2 ^ k : ℕ)) atTop
      (𝓝 (a / q)) := fun a => (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp pow
  simp only [fun k => w926773 (Nat.two_pow_pos k) hc]
  convert (lim (c + 1)).sub (lim c) using 2
  push_cast
  ring

theorem w522300 (I : Finset v642603) (w644953 : v257026 v642603) :
    Tendsto (fun k => w631387 (v642603.v923614 k I) fun ω => w253013 I (v642603.approx k ω) w644953) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (w855532.size (n : v642603))))) := by
  have : ∀ k, (w631387 (v642603.v923614 k I) fun ω => w253013 I (v642603.approx k ω) w644953) =
      ∏ n ∈ I, v780494 fun d : Fin (2 ^ k) => w855532.size n * d / 2 ^ k = w644953 n := fun k => by
    rw [← w627800 subset_rfl fun n d => w855532.size n * d / 2 ^ k = w644953 n]
    exact w262259 fun a => w359708.w947243.trans (forall₂_congr fun n _ => Fin.ext_iff)
  simp only [this]
  convert tendsto_finsetProd I fun n _ => w849290 (w644953 n).2 using 2
  rw [← Finset.prod_coe_sort I]
  simp

theorem w528762 (k : ℕ) (ω : v257026 w656522) (n : v642603) :
    v642603.v436608 (k + 1) ω n = 2 * v642603.v436608 k ω n + ω (n.v046045 k) := by
  rw [v642603.v436608, Finset.sum_range_succ, v642603.v436608, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : k + 1 - 1 - j = k - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
    rw [this]
    ring
  · simp

theorem w990082 (k i : ℕ) (ω : v257026 w656522) (n : v642603) : v642603.v436608 k ω n * 2 ^ i ≤ v642603.v436608 (k + i) ω n ∧
    v642603.v436608 (k + i) ω n < (v642603.v436608 k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (ω (n.v046045 (k + i)) : ℕ) < 2 := Fin.is_lt _
    rw [← add_assoc, w528762, pow_succ, ← mul_assoc, ← mul_assoc]
    omega

theorem w262644 {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (Nat.le_succ m)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact (Finset.card_insert_le _ _).trans (by simp only [Nat.succ_eq_add_one] at this; omega)
    · exact ih.trans this

theorem w799245 (hk : k ≤ k') {n : v642603} (w513829 : v642603.v923614 k {n} ⊆ J) :
    w631387 J (fun ω => v642603.approx k ω n ≠ v642603.approx k' ω n) ≤ w855532.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  set f : ℕ → ℕ := fun d => w855532.size n * d / 2 ^ k with hf
  have mono : Monotone f := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have scale : ∀ d, f d = w855532.size n * (d * 2 ^ i) / 2 ^ (k + i) := fun d => by
    rw [pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos i)]
  calc w631387 J (fun ω => v642603.approx k ω n ≠ v642603.approx (k + i) ω n)
      ≤ w631387 J fun ω => ∀ n' ∈ ({n} : Finset v642603), f (v642603.v436608 k ω n') ≠ f (v642603.v436608 k ω n' + 1) := by
        refine w344807 fun a ne n' hn' e => ne (Fin.ext ?_)
        obtain rfl := Finset.mem_singleton.1 hn'
        obtain ⟨h₁, h₂⟩ := w990082 k i (v973109 J a) n'
        refine le_antisymm ((scale _).trans_le ?_) (le_trans ?_ ((scale _).symm.trans e.symm).le)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₁)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂.le)
    _ = v780494 fun d : Fin (2 ^ k) => f d ≠ f (d + 1) := by
        rw [w627800 w513829 fun _ d => f d ≠ f (d + 1), Finset.prod_singleton]
    _ ≤ w855532.size n / 2 ^ k := by
        have := w262644 mono (2 ^ k)
        rw [show f (2 ^ k) = w855532.size n from Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Finset.card_filter, Finset.sum_range, ← Finset.card_filter] at this
        rw [w005883, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        gcongr

theorem w247093 (hk : k ≤ k') (w513829 : v642603.v923614 k I ⊆ J) :
    w631387 J (fun ω => ¬ w253013 I (v642603.approx k ω) (v642603.approx k' ω)) ≤ (∑ n ∈ I, w855532.size n : ℝ) / 2 ^ k := by
  rw [Finset.sum_div]
  refine le_trans (w344807 fun a h => ?_) ((w521121 I fun n a =>
    v642603.approx k (v973109 J a) n ≠ v642603.approx k' (v973109 J a) n).trans (Finset.sum_le_sum fun n hn =>
      w799245 hk ((w633829 le_rfl (Finset.singleton_subset_iff.2 hn)).trans w513829)))
  simpa [w359708.w947243] using h

end w226869
end w357961
