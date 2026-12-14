module
public import P.M45971
public import P.M74183

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
namespace w609915
open w357961 w357961.w080701

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {m : ℕ}

theorem w575385 (v v' : O) : w909024 b m (v + v') = w909024 b m v + w909024 b m v' := by
  funext j
  simp [w909024]

theorem w800462 (w : O) : w909024 b m ((m : ℤ) • w) = 0 := by
  funext j
  simp only [w909024, map_zsmul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, Pi.zero_apply]

theorem w147857 [NeZero m] (x : w778835 D m) : w909024 b m (w136914 b x) = x := by
  funext j
  simp only [w909024, w136914]
  rw [Module.Basis.repr_sum_self]
  simp

theorem w793303 {v v' : O} (h : w909024 b m v = w909024 b m v') :
    ∃ w : O, v = v' + (m : ℤ) • w := by
  have hd : ∀ j, (m : ℤ) ∣ b.repr v j - b.repr v' j := fun j =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h j).symm
  refine ⟨∑ j, ((b.repr v j - b.repr v' j) / m) • b j, b.repr.injective (Finsupp.ext fun j => ?_)⟩
  simp only [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_sum_self]
  rw [Int.mul_ediv_cancel' (hd j)]
  ring

theorem w607368 (t : O) {v v' : O} (h : w909024 b m v = w909024 b m v') :
    w909024 b m (t * v) = w909024 b m (t * v') := by
  obtain ⟨w, rfl⟩ := w793303 b h
  rw [mul_add, mul_smul_comm, w575385, w800462, add_zero]

def v500393 (t : O) (x : w778835 D m) : w778835 D m := w909024 b m (t * w136914 b x)

theorem w035397 [NeZero m] {v l t v' : O} (h : v = l + t * v') :
    w909024 b m v = w909024 b m l + v500393 b t (w909024 b m v') := by
  rw [h, w575385]
  unfold v500393
  rw [w607368 b t (w147857 b (w909024 b m v')).symm]

theorem w368381 {ι : Type} (s : Finset ι) (A : ι → w131897 → Prop) :
    v780494 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, v780494 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, v724198.w206529 (fun ω h => by simp at h)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (v724198.w268309 (B := A i) (C := fun ω => ∃ i ∈ s, A i ω) ?_) (by linarith)
    intro ω h1 h2 h3
    obtain ⟨i', hi', h⟩ := h3
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact h1 h
    · exact h2 ⟨i', hi', h⟩

variable (n k : ℕ) (a : ℕ → O)

def w510865 (g : ℕ → w778835 D m) : ℕ → w778835 D m
  | 0 => g n
  | d + 1 => if k < n - (d + 1) then g (n - (d + 1)) + v500393 b (a (n - (d + 1))) (w510865 g d)
      else g (n - (d + 1))

def w679740 (g : ℕ → w778835 D m) (j : ℕ) : w778835 D m := w510865 b n k a g (n - j)

theorem w035063 (g : ℕ → w778835 D m) : w679740 b n k a g n = g n := by
  simp [w679740, w510865]

theorem w286828 (g : ℕ → w778835 D m) {j : ℕ} (hkj : k < j) (hjn : j < n) :
    w679740 b n k a g j = g j + v500393 b (a j) (w679740 b n k a g (j + 1)) := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [w679740, e1, w510865, e2, ite_eq_left hkj]
  rfl

theorem w807715 (g : ℕ → w778835 D m) {j : ℕ} (hkj : ¬ k < j) (hjn : j < n) : w679740 b n k a g j = g j := by
  have e1 : n - j = n - (j + 1) + 1 := by omega
  have e2 : n - (n - (j + 1) + 1) = j := by omega
  rw [w679740, e1, w510865, e2, ite_eq_right hkj]

def w613186 (g : Fin (n + 1) → w778835 D m) (j : ℕ) : w778835 D m := if h : j < n + 1 then g ⟨j, h⟩ else 0

theorem w202780 (g : Fin (n + 1) → w778835 D m) {j : ℕ} (hj : j < n + 1) : w613186 n g j = g ⟨j, hj⟩ := by
  simp [w613186, hj]

def w881442 (g : Fin (n + 1) → w778835 D m) : Fin (n + 1) → w778835 D m := fun j => w679740 b n k a (w613186 n g) j

def w161941 (e : Fin (n + 1) → w778835 D m) : Fin (n + 1) → w778835 D m := fun j =>
  if k < (j : ℕ) ∧ (j : ℕ) < n then e j - v500393 b (a j) (w613186 n e (j + 1)) else e j

theorem w125107 (g : Fin (n + 1) → w778835 D m) : w161941 b n k a (w881442 b n k a g) = g := by
  funext ⟨j, hj⟩
  simp only [w161941, w881442, Fin.val_mk]
  split_ifs with h
  · have h1 : w613186 n (w881442 b n k a g) (j + 1) = w679740 b n k a (w613186 n g) (j + 1) := by
      rw [w202780 n _ (show j + 1 < n + 1 by omega)]
      rfl
    rw [h1, w286828 b n k a _ h.1 h.2, w202780 n g hj, add_sub_cancel_right]
  · by_cases hjn : j < n
    · rw [w807715 b n k a _ (fun hk => h ⟨hk, hjn⟩) hjn, w202780 n g hj]
    · obtain rfl : j = n := by omega
      rw [w035063, w202780 _    g hj]

theorem w408965 : Function.Injective (w881442 b n k a (m := m)) :=
  Function.LeftInverse.injective (w125107 b n k a)

def w451430 [NeZero m] : (Fin (n + 1) → w778835 D m) ≃ (Fin (n + 1) → w778835 D m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (w408965 b n k a))

theorem w231328 [NeZero m] (hk : k ≤ n) (ℓ H : ℕ → w131897 → O) {F : w131897 → (Fin (n + 1) → w778835 D m)}
    (hF : w369767 F) (ε : Fin (n + 1) → ℝ)
    (w826622 : ∀ j : Fin (n + 1), v780494 (fun ω => F ω j ≠ w909024 b m (ℓ j ω)) ≤ ε j) {w : ℝ} (hw : 0 ≤ w)
    (w800715 : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n → v780494 (fun ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω) ≤ w) :
    ∃ E : w131897 → (Fin (n + 1) → w778835 D m), w369767 E ∧
      v780494 (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ w909024 b m (H j ω)) ≤ ∑ j, ε j + n * w := by
  refine ⟨fun ω => w451430 b n k a (F ω), w063112.w523873 hF _, ?_⟩
  have key : ∀ ω, (∀ j : Fin (n + 1), F ω j = w909024 b m (ℓ j ω)) →
      (∀ j ∈ Finset.Ioo k n, H j ω = ℓ j ω + a j * H (j + 1) ω) →
      ∀ d j, n - j = d → j < n + 1 → j ≠ k → w679740 b n k a (w613186 n (F ω)) j = w909024 b m (H j ω) := by
    intro ω hF' hC d
    induction d with
    | zero =>
      intro j hd hj hjk
      have w999132 : k < n := by omega
      rw [show j = n by omega, w035063, htop w999132, w202780 n _ (Nat.lt_succ_self n)]
      exact hF' ⟨n, Nat.lt_succ_self n⟩
    | succ d ih =>
      intro j hd hj hjk
      have hjn : j < n := by omega
      have w504469 : w613186 n (F ω) j = w909024 b m (ℓ j ω) := by
        rw [w202780 n _ hj]
        exact hF' ⟨j, hj⟩
      by_cases hkj : k < j
      · rw [w286828 b n k a _ hkj hjn, ih (j + 1) (by omega) (by omega) (by omega), w504469]
        exact (w035397 b (hC j (Finset.mem_Ioo.mpr ⟨hkj, hjn⟩))).symm
      · rw [w807715 b n k a _ hkj hjn, w504469, w800715 j (by omega)]
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ w451430 b n k a (F ω) j ≠ w909024 b m (H j ω)) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), F ω j ≠ w909024 b m (ℓ j ω)) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a j * H (j + 1) ω) := by
    rintro ω ⟨j, hjk, w713276⟩
    by_contra hc
    push_neg at hc
    exact w713276 (key ω (fun j => hc.1 j (Finset.mem_univ _)) hc.2 _ j rfl j.2 hjk)
  refine le_trans (v724198.w344807 hsub) (le_trans (v724198.w268309 (fun ω h1 h2 h => h.elim h1 h2)) ?_)
  refine add_le_add ?_ ?_
  · exact le_trans (w368381 Finset.univ (fun j ω => F ω j ≠ w909024 b m (ℓ j ω)))
      (Finset.sum_le_sum fun j _ => w826622 j)
  · refine le_trans (w368381 (Finset.Ioo k n) (fun j ω => H j ω ≠ ℓ j ω + a j * H (j + 1) ω))
      (le_trans (Finset.sum_le_sum fun j hj =>
        hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2) ?_)
    rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
    gcongr
    exact_mod_cast (by omega : n - k - 1 ≤ n)

end w609915
end w883580.Field
