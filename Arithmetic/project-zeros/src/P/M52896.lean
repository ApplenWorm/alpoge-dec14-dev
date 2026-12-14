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
  rw [v642603.v436608, Finset.sum_range fun j => (ω (n.v046045 j) : ℕ) * 2 ^ (k - 1 - j), w759130,
      Equiv.trans_apply,
    finFunctionFinEquiv_apply]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  show _ = (ω (n.v046045 (Fin.rev (Fin.rev j) : ℕ)) : ℕ) * 2 ^ (Fin.rev j : ℕ)
  rw [Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

theorem w583152 (k : ℕ) (ω : v257026 w656522) (n : v642603) : v642603.v436608 k ω n < 2 ^ k :=
  w026488 k ω n ▸ Fin.isLt _
end w226869

theorem v642603.w519260 (k : ℕ) (ω : v257026 w656522) (n : v642603) :
    w855532.size n * v642603.v436608 k ω n / 2 ^ k < w855532.size n := by
  have h2 := w855532.two_le n
  have hd := w226869.w583152 k ω n
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by nlinarith)

def v642603.approx (k : ℕ) (ω : v257026 w656522) : v257026 v642603 := fun n => ⟨_, v642603.w519260 k ω n⟩
def v642603.v923614 (k : ℕ) (I : Finset v642603) : Finset w656522 := I.biUnion fun n =>
    (Finset.range k).image n.v046045
def w142571.pull (k : ℕ) (x : w142571 v642603) : w142571 w656522 :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (v642603.approx k) (x t)

namespace w226869
open w932335
variable {I I' : Finset v642603} {J : Finset w656522} {k k' : ℕ}

theorem w724469 {n n' : v642603} {j j' : ℕ} (h : n.v046045 j = n'.v046045 j') : n = n' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.1 h1
  exact ⟨Prod.ext h3 h4, h2⟩

theorem w394767 {b : w656522} : b ∈ v642603.v923614 k I ↔ ∃ n ∈ I, ∃ j < k, n.v046045 j = b := by
  simp only [v642603.v923614, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]

theorem w633829 (hk : k ≤ k') (hI : I ⊆ I') : v642603.v923614 k I ⊆ v642603.v923614 k' I' := by
  intro b hb
  obtain ⟨n, hn, j, hj, rfl⟩ := w394767.1 hb
  exact w394767.2 ⟨n, hI hn, j, hj.trans_le hk, rfl⟩

theorem w148986 (w513829 : v642603.v923614 k I ⊆ J) : w253013 J ≤
    Setoid.comap (v642603.approx k) (w253013 I) := by
  intro ω ω' h
  rw [Setoid.comap_rel, w359708.w947243]
  intro n hn
  have hd : v642603.v436608 k ω n = v642603.v436608 k ω' n :=
    Finset.sum_congr rfl fun j hj => by
      rw [w359708.w947243.1 h _ (w513829 (w394767.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  exact Fin.ext (by simp only [v642603.approx, hd])

def w631387 {N : Type} [w855532 N] [DecidableEq N] (J : Finset N) (p : v257026 N → Prop) : ℝ :=
  v780494 fun a : (n : J) → Fin (w855532.size (n : N)) => p (v973109 J a)

private def w365392 (w513829 : v642603.v923614 k I ⊆ J) : (J → Fin 2) →+ (I → Fin k → Fin 2) where
  toFun a i j := a ⟨i.1.v046045 j, w513829 (w394767.2 ⟨i.1, i.2, j, j.2, rfl⟩)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem w573264 (w513829 : v642603.v923614 k I ⊆ J) : Function.Surjective (w365392 w513829) := by
  intro c
  have hinj : Function.Injective fun p : I × Fin k =>
      (⟨p.1.1.v046045 p.2, w513829 (w394767.2 ⟨p.1.1, p.1.2, p.2, p.2.2, rfl⟩)⟩ : J) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨h1, h2⟩ := w724469 (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) (Fin.ext h2)
  obtain ⟨a, ha⟩ := hinj.surjective_comp_right fun p => c p.1 p.2
  exact ⟨a, funext fun i => funext fun j => congrFun ha (i, j)⟩

private theorem w741091 (w513829 : v642603.v923614 k I ⊆ J) (a : J → Fin 2) (i : I) :
    v642603.v436608 k (v973109 J a) i = w759130 k (w365392 w513829 a i) := by
  rw [w026488]
  congr 2
  funext j
  have hb : (i : v642603).v046045 j ∈ J := w513829 (w394767.2 ⟨i.1, i.2, j, j.2, rfl⟩)
  simp [v973109, w365392, hb]

private theorem w439959 (m : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    #(univ.filter fun d : Fin m => g d) = #((range m).filter g) := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
  rfl

theorem w627800 (w513829 : v642603.v923614 k I ⊆ J) (p : v642603 → ℕ → Prop) :
    w631387 J (fun ω => ∀ n ∈ I, p n (v642603.v436608 k ω n)) = ∏ n ∈ I, v780494 fun d : Fin (2 ^ k) =>
        p n d := by
  show v780494 (fun a : J → Fin 2 => ∀ n ∈ I, p n (v642603.v436608 k (v973109 J a) n)) = _
  have key : ∀ a : J → Fin 2, (∀ n ∈ I, p n (v642603.v436608 k (v973109 J a) n)) ↔
      ∀ i : I, p i (w759130 k (w365392 w513829 a i)) := fun a =>
    ⟨fun h i => w741091 w513829 a i ▸ h i i.2, fun h n hn =>
        w741091 w513829 a ⟨n, hn⟩ ▸ h ⟨n, hn⟩⟩
  rw [w262259 key]
  refine (w378202 (w365392 w513829) (w573264 w513829) fun c => ∀ i : I,
      p i (w759130 k (c i))).trans ?_
  refine (w653800 (Equiv.piCongrRight fun _ : I => w759130 k) fun d => ∀ i : I,
      p i (d i)).trans ?_
  exact (w022257 fun (i : I) (d : Fin (2 ^ k)) => p i d).trans
    (Finset.prod_coe_sort I fun n => v780494 fun d : Fin (2 ^ k) => p n d)

private theorem w008907 {q m c d : ℕ} (hm : 0 < m) (hq : 0 < q) :
    q * d / m = c ↔ ⌈(c / q : ℝ) * m⌉₊ ≤ d ∧ d < ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : (c : ℝ) * m ≤ d * q ↔ c * m ≤ q * d := by
    norm_cast
    rw [mul_comm d]
  have e2 : (d : ℝ) * q < ((c + 1 : ℕ) : ℝ) * m ↔ q * d < (c + 1) * m := by
    norm_cast
    rw [mul_comm d]
  rw [Nat.ceil_le, Nat.lt_ceil, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq',
      lt_div_iff₀ hq', e1, e2,
    ← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
  generalize q * d / m = x
  omega

theorem w926773 {q m c : ℕ} (hm : 0 < m) (hc : c < q) : v780494 (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : 0 < q := by omega
  have hB : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m :=
      Nat.ceil_le.2 <| mul_le_of_le_one_left (Nat.cast_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast hc) (Nat.cast_nonneg _))
  have hAB : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ :=
      Nat.ceil_mono (by gcongr; exact_mod_cast c.le_succ)
  have hcard : #(univ.filter fun d : Fin m => q * (d : ℕ) / m = c) =
      ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ - ⌈(c / q : ℝ) * m⌉₊ := by
    rw [w439959 m fun d => q * d / m = c, ← Nat.card_Ico]
    congr 1
    ext d
    simp only [mem_filter, mem_range, mem_Ico, w008907 hm hq]
    omega
  rw [w005883, hcard, Fintype.card_fin, Nat.cast_sub hAB, sub_div]

theorem w849290 {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => v780494 fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have key := ((tendsto_nat_ceil_mul_div_atTop (a := ((c + 1 : ℕ) / q : ℝ))
      (by positivity)).comp h2).sub
    ((tendsto_nat_ceil_mul_div_atTop (a := (c / q : ℝ)) (by positivity)).comp h2)
  have e : ((c + 1 : ℕ) / q : ℝ) - c / q = 1 / q := by
    push_cast
    ring
  rw [e] at key
  refine key.congr fun k => ?_
  simp [w926773 (by positivity : 0 < 2 ^ k) hc]

theorem w522300 (I : Finset v642603) (w644953 : v257026 v642603) :
    Tendsto (fun k => w631387 (v642603.v923614 k I) fun ω => w253013 I (v642603.approx k ω) w644953) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (w855532.size (n : v642603))))) := by
  have h : ∀ k, w631387 (v642603.v923614 k I) (fun ω => w253013 I (v642603.approx k ω) w644953) =
      ∏ n ∈ I, v780494 fun d : Fin (2 ^ k) => w855532.size n * (d : ℕ) / 2 ^ k = w644953 n := fun k =>
    (w262259 fun a => by simp only [w359708.w947243, Fin.ext_iff, v642603.approx]).trans
      (w627800 subset_rfl fun n d => w855532.size n * d / 2 ^ k = w644953 n)
  have hc : (1 / Fintype.card ((n : I) → Fin (w855532.size (n : v642603))) : ℝ) =
      ∏ n ∈ I, 1 / (w855532.size n : ℝ) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, one_div, Finset.prod_inv_distrib]
    rw [Finset.prod_coe_sort I fun n => (w855532.size n : ℝ)]
  rw [hc]
  exact (tendsto_finsetProd I fun n _ => w849290 (w644953 n).isLt).congr fun k => (h k).symm

theorem w528762 (k : ℕ) (ω : v257026 w656522) (n : v642603) :
    v642603.v436608 (k + 1) ω n = 2 * v642603.v436608 k ω n + ω (n.v046045 k) := by
  simp only [v642603.v436608, Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero,
    mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show k - j = k - 1 - j + 1 by have := Finset.mem_range.1 hj; omega, pow_succ]
  ring

theorem w990082 (k i : ℕ) (ω : v257026 w656522) (n : v642603) : v642603.v436608 k ω n * 2 ^ i ≤
    v642603.v436608 (k + i) ω n ∧
    v642603.v436608 (k + i) ω n < (v642603.v436608 k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, w528762, pow_succ]
    have hb : (ω (n.v046045 (k + i)) : ℕ) < 2 := (ω _).isLt
    constructor <;> nlinarith [ih.1, ih.2]

theorem w262644 {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hm := hf (Nat.le_add_right m 1)
    split_ifs with h
    · have := lt_of_le_of_ne hm h
      exact (Finset.card_insert_le _ _).trans (by omega)
    · exact ih.trans hm

theorem w799245 (hk : k ≤ k') {n : v642603} (w513829 : v642603.v923614 k {n} ⊆ J) :
    w631387 J (fun ω => v642603.approx k ω n ≠ v642603.approx k' ω n) ≤ w855532.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf : Monotone fun d => w855532.size n * d / 2 ^ k :=
    fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have key : ∀ ω : v257026 w656522, v642603.approx k ω n ≠ v642603.approx (k + i) ω n →
      w855532.size n * v642603.v436608 k ω n / 2 ^ k ≠
          w855532.size n * (v642603.v436608 k ω n + 1) / 2 ^ k := by
    intro ω w713276 heq
    obtain ⟨h1, h2⟩ := w990082 k i ω n
    refine w713276 (Fin.ext (le_antisymm ?_ ?_))
    all_goals
      simp only [v642603.approx]
      rw [show 2 ^ (k + i) = 2 ^ i * 2 ^ k by rw [pow_add, mul_comm], ← Nat.div_div_eq_div_mul]
    · refine Nat.div_le_div_right ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h1
    · refine (Nat.div_le_div_right (Nat.div_le_of_le_mul ?_)).trans heq.ge
      have := Nat.mul_le_mul_left (w855532.size n) h2.le
      linarith
  calc w631387 J (fun ω => v642603.approx k ω n ≠ v642603.approx (k + i) ω n)
      ≤ w631387 J (fun ω => ∀ m ∈ ({n} : Finset v642603), w855532.size n * v642603.v436608 k ω m / 2 ^ k ≠
          w855532.size n * (v642603.v436608 k ω m + 1) / 2 ^ k) :=
        w344807 fun a h => by simpa only [Finset.mem_singleton, forall_eq] using key _ h
    _ = v780494 fun d : Fin (2 ^ k) => w855532.size n * (d : ℕ) / 2 ^ k ≠
        w855532.size n * (d + 1) / 2 ^ k :=
        (w627800 w513829 fun _ d => w855532.size n * d / 2 ^ k ≠
            w855532.size n * (d + 1) / 2 ^ k).trans
          (Finset.prod_singleton _ _)
    _ ≤ w855532.size n / 2 ^ k := by
        rw [w005883, w439959 (2 ^ k) fun d => w855532.size n * d / 2 ^ k ≠
            w855532.size n * (d + 1) / 2 ^ k,
          Fintype.card_fin]
        have h := w262644 hf (2 ^ k)
        rw [Nat.mul_div_cancel _ (by positivity)] at h
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem w247093 (hk : k ≤ k') (w513829 : v642603.v923614 k I ⊆ J) :
    w631387 J (fun ω => ¬ w253013 I (v642603.approx k ω) (v642603.approx k' ω)) ≤
        (∑ n ∈ I, w855532.size n : ℝ) / 2 ^ k := by
  calc w631387 J (fun ω => ¬ w253013 I (v642603.approx k ω) (v642603.approx k' ω))
      ≤ ∑ n ∈ I, w631387 J fun ω => v642603.approx k ω n ≠ v642603.approx k' ω n := by
        refine (w344807 fun a h => ?_).trans
          (w521121 I fun n a => v642603.approx k (v973109 J a) n ≠ v642603.approx k' (v973109 J a) n)
        simpa [w359708.w947243] using h
    _ ≤ ∑ n ∈ I, (w855532.size n : ℝ) / 2 ^ k := Finset.sum_le_sum fun n hn =>
        w799245 hk ((w633829 le_rfl (Finset.singleton_subset_iff.2 hn)).trans w513829)
    _ = _ := by simp [Finset.sum_div]

end w226869
end w357961
