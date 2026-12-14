import P.M86076
import P.M37183
import P.M58570

set_option autoImplicit false
noncomputable section
namespace w399838.w476069
open Matrix w581521 w581521.L w581521.w476069 w581521.LT.A w581521.w556393.w786757
open w692049 (w555103)

inductive w496833 {V : Type} [AddCommGroup V] (M : Set V) : ℕ → V → Prop
  | zero (k) : w496833 M k 0
  | add {k x y} : x ∈ M ∨ -x ∈ M → w496833 M k y → w496833 M (k + 1) (x + y)
section
variable {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {M : Set V} {M' : Set V'} {k k' : ℕ} {x y : V}
theorem w496833.le (a : w496833 M k x) : ∀ {k'}, k ≤ k' → w496833 M k' x := by
  induction a with
  | zero => exact fun _ => .zero _
  | add u _ ih => exact fun {k'} e => Nat.sub_add_cancel (le_of_add_le_right e) ▸ .add u (ih (by omega))
theorem w496833.v122109 (u : x ∈ M) : w496833 M 1 x := add_zero x ▸ .add (.inl u) (.zero 0)
theorem w496833.v678372 (a : w496833 M k x) (b : w496833 M k' y) : w496833 M (k' + k) (x + y) := by
  induction a with
  | zero => exact (zero_add y).symm ▸ b.le le_self_add
  | add u _ ih => exact (add_assoc _ _ y).symm ▸ .add u ih
theorem w496833.v480196 (a : w496833 M k x) : w496833 M k (-x) := by
  induction a with
  | zero => exact (neg_zero : -(0 : V) = 0).symm ▸ .zero _
  | add u _ ih => rw [neg_add]; exact .add (by simpa using u.symm) ih
theorem w496833.map (T : V →+ V') (t : ∀ x ∈ M, w496833 M' k' (T x)) (a : w496833 M k x) : w496833 M' (k * k') (T x) := by
  induction a with
  | zero => exact (map_zero T).symm ▸ .zero _
  | add u _ ih => rw [map_add, add_one_mul]; exact (u.elim (t _) fun v => by simpa using (t _ v).v480196).v678372 ih
theorem w496833.w846178 (u : x ∈ M) (z : ℤ) : w496833 M z.natAbs (z • x) := by
  have : ∀ n : ℕ, w496833 M n (n • x) := fun n => n.rec ((zero_smul ℕ x).symm ▸ .zero _) fun n ih => succ_nsmul' x n ▸ .add (.inl u) ih
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  exacts [by simpa using this n, by simpa using (this n).v480196]
theorem w496833.int {c : ℂ} (a : w496833 {1} k c) : ∃ z : ℤ, z.natAbs ≤ k ∧ c = z := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | add u _ ih =>
    obtain ⟨z, p, rfl⟩ := ih
    exact u.elim (fun u => ⟨1 + z, by omega, by simp [show _ = (1 : ℂ) from u]⟩) fun u =>
      ⟨-1 + z, by omega, by simp [neg_eq_iff_eq_neg.1 (show _ = (1 : ℂ) from u)]⟩
end
variable {N l R j : ℕ} {H : w555103 N l} {e f : Fin l → w295602 N ℂ} {ε : ℤˣ} {x y : w295602 N ℂ} {M : Set (w295602 N ℂ)}
variable (H e) in
inductive w463224 : ℕ → w295602 N ℂ → Prop
  | one (k) : w463224 0 (e k)
  | w059037 (k) {j x} : w463224 j x → w463224 (j + 1) (B H.L (e k) x)
variable (H) in
def w351293 : Set (w295602 N ℂ) := {h | ∃ ν, (∀ k, (ν k).natAbs ≤ 2) ∧ v405338 H ν h}
variable (H e) in
def w271790 : Set (w295602 N ℂ) := w351293 H ∪ {x | ∃ j, w463224 H e j x}
variable (H ε e f) in
structure w892023 : Prop where
  σ : Std H
  he : ∀ k ν h, v405338 H ν h → B H.L h (e k) = (ε * ν k : ℤ) • e k
  w160708 : ∀ i j, B H.L (f j) (e i) ∈ w351293 H
  gen : ∀ a, 0 < ε * H.wt a ⬝ᵥ 1 → ∃ k, ∃ c : ℂ, c ≠ 0 ∧ (e k = c • w779527 a ∨ ∃ j, H.wt j ≠ 0 ∧ ε * H.wt a ⬝ᵥ 1 = ε * H.wt j ⬝ᵥ 1 + 1 ∧
    B H.L (e k) (w779527 j) = c • w779527 a)
theorem w806693 {C} (t : ∀ k, ∀ y ∈ M, w496833 M C (B H.L (e k) y)) (m : w463224 H e j x) : ∀ y ∈ M, w496833 M ((2 * C) ^ (j + 1)) (B H.L x y) := by
  induction m with
  | one k => exact fun y u => (t k y u).le (by rw [pow_one]; omega)
  | w059037 k _ ih =>
    intro y u
    rw [← sub_eq_iff_eq_add.2 (w707046 _ _ _), sub_eq_add_neg]
    exact (((ih y u).map (B H.L _).toAddMonoidHom (t k)).v678372 ((t k y u).map (B H.L _).toAddMonoidHom ih).v480196).le (le_of_eq (by ring))
namespace w892023
variable (g : w892023 H e f ε)
include g
theorem wt (m : w463224 H e j x) {ν h} (c : v405338 H ν h) : ∃ z : ℤ, B H.L h x = (ε * z : ℤ) • x ∧ (ν = 1 → z = j + 1) ∧
    ((∀ k, (ν k).natAbs ≤ 2) → z.natAbs ≤ 2 * (j + 1)) := by
  induction m with
  | one k => exact ⟨_, g.he k ν h c, fun u => by simp [u], fun u => u k⟩
  | w059037 k _ ih =>
    obtain ⟨z, a, b, d⟩ := ih
    exact ⟨ν k + z, by rw [w707046, g.he k ν h c, a, map_zsmul, map_zsmul, LinearMap.smul_apply, mul_add, add_smul],
      fun u => by rw [b u, u]; push_cast; exact add_comm _ _, fun u => by have := u k; have := d u; omega⟩
theorem ht (m : w463224 H e j x) {a} (z : x a ≠ 0) : H.wt a ⬝ᵥ 1 = ε * (j + 1) := by
  obtain ⟨h, c⟩ := v819051 g.σ 1
  obtain ⟨z', p, q, -⟩ := g.wt m c
  have := congrFun p a
  rw [w002704 c.1, c.2, q rfl, Pi.smul_apply, zsmul_eq_mul] at this
  exact Int.cast_injective (mul_right_cancel₀ z this)
theorem v725453 (m : w463224 H e j x) : x = 0 ∨ j + 1 < N := or_iff_not_imp_left.2 fun z => by
  obtain ⟨a, u⟩ := Function.ne_iff.1 z
  have := (w161048 g.σ a).1
  rw [g.ht m u, Int.natAbs_mul, Int.units_natAbs] at this
  omega
theorem up (k) : ∀ y ∈ w271790 H e, w496833 (w271790 H e) 2 (B H.L (e k) y) := by
  rintro y (⟨ν, a, c⟩ | ⟨j, m⟩)
  · rw [v365672, g.he k ν y c]
    exact (w496833.w846178 (.inr ⟨_, .one k⟩) _).v480196.le (by simpa [Int.natAbs_mul] using a k)
  · exact (w496833.v122109 (.inr ⟨_, .w059037 k m⟩)).le one_le_two
theorem w364621 (m : w463224 H e j x) (u : y ∈ w351293 H) : w496833 (w271790 H e) (2 * (j + 1)) (B H.L y x) := by
  obtain ⟨ν, a, c⟩ := u
  obtain ⟨z, p, -, q⟩ := g.wt m c
  exact p ▸ (w496833.w846178 (.inr ⟨_, m⟩) _).le (by simpa [Int.natAbs_mul] using q a)
theorem w807418 (k) (m : w463224 H e j x) : w496833 (w271790 H e) (4 ^ j) (B H.L (f k) x) := by
  induction m with
  | one i => exact .v122109 (.inl (g.w160708 i k))
  | @w059037 i j _ m ih =>
    have := Nat.lt_pow_self (n := j) (by omega : 1 < 4)
    exact w707046 (f k) _ _ ▸ ((g.w364621 m (g.w160708 i k)).v678372 (ih.map (B H.L _).toAddMonoidHom (g.up i))).le (by omega)
theorem v532100 (n : ℕ) : ∀ a, ε * H.wt a ⬝ᵥ 1 = n + 1 → ∃ c : ℂ, c ≠ 0 ∧ w463224 H e n (c • w779527 a) := by
  induction n with
  | zero =>
    intro a u
    obtain ⟨k, c, p, q | ⟨j, q, r, -⟩⟩ := g.gen a (by omega)
    exacts [⟨c, p, q ▸ .one k⟩, (mul_ne_zero ε.ne_zero (v011509.w546576 (Λ := ⊤) g.σ j q trivial) (by omega)).elim]
  | succ n ih =>
    intro a u
    obtain ⟨k, c, p, q | ⟨j, -, r, q⟩⟩ := g.gen a (by omega)
    · rw [g.ht (.one k) (a := a) (by simpa [q] using p), ← mul_assoc, ← Units.val_mul, Int.units_mul_self] at u
      simp at u; omega
    · obtain ⟨d, s, t⟩ := ih j (by omega)
      exact ⟨d * c, mul_ne_zero s p, by simpa only [map_smul, q, smul_smul] using t.w059037 k⟩
theorem v847465 {ε'} (g' : w892023 H f e ε') (hM : M = w271790 H e ∪ w271790 H f) (m : w463224 H e j x) : ∀ y ∈ M, w496833 M ((2 * 4 ^ N) ^ N) (B H.L x y) := by
  have s : ∀ {M' k x}, M' ⊆ M → w496833 M' k x → w496833 M k x := fun a b => (b.map (.id _) fun x u => .v122109 (a u)).le (Nat.mul_one _).le
  rcases g.v725453 m with rfl | p
  · exact fun y _ => by simpa using w496833.zero _
  have q := Nat.lt_pow_self (n := N) (by omega : 1 < 4)
  refine fun y u => (w806693 (C := 4 ^ N) (fun k y u => ?_) m y u).le (Nat.pow_le_pow_right (by omega) p.le)
  rcases hM ▸ u with u | u | ⟨i, u⟩
  · exact (s (hM ▸ Set.subset_union_left) (g.up k y u)).le (by omega)
  · exact (s (hM ▸ Set.subset_union_left) (g.up k y (.inl u))).le (by omega)
  · rcases g'.v725453 u with rfl | r
    exacts [by simpa using w496833.zero _, (s (hM ▸ Set.subset_union_right) (g'.w807418 k u)).le (Nat.pow_le_pow_right (by omega) (by omega))]
end w892023
theorem w037214 {i j} (a) : B H.L (w779527 i) (w779527 j) a = H.L.c i a j := by simp [w532108, w689330]
theorem w979259 {i i' m ν a} (c : w129986 H i i' m ν) (p : 0 < H.wt a ⬝ᵥ ν) {d : ℂ} (d0 : d ≠ 0) (u : ε * H.wt i ⬝ᵥ 1 = 1) : ∃ c : ℂ, c ≠ 0 ∧
    (d • w779527 i = c • w779527 a ∨ ∃ j, H.wt j ≠ 0 ∧ ε * H.wt a ⬝ᵥ 1 = ε * H.wt j ⬝ᵥ 1 + 1 ∧ B H.L (d • w779527 i) (w779527 j) = c • w779527 a) := by
  obtain ⟨j, q⟩ := v011509.v105279 c p
  have w := H.w779923 _ _ _ q
  by_cases z : H.wt j = 0
  · exact ⟨d, d0, .inl (by rw [H.one i a (by rw [w, z, add_zero]) c.v579514])⟩
  refine ⟨d * H.L.c i a j, mul_ne_zero d0 (Int.cast_ne_zero.2 q), .inr ⟨j, z, by rw [w, add_dotProduct, mul_add, u, add_comm], funext fun t => ?_⟩⟩
  rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, w037214]
  by_cases v : t = a
  · simp [v]
  · simp [v, not_not.1 fun r : H.L.c i t j ≠ 0 => v (H.one a t (w.trans (H.w779923 _ _ _ r).symm) (v011509.w261365 p.ne')).symm]
theorem w083519 (σ : Std H) {b : Fin l → Fin N} (hb : ∀ k, H.wt (b k) = Pi.single k 1) : ∃ f, w892023 H (w779527 ∘ b) f 1 ∧ w892023 H f (w779527 ∘ b) (-1) := by
  choose o m V c using fun k => σ.w672810 (i := b k) (by simp [hb])
  have m0 : ∀ k, ((m k : ℂ) / 2)⁻¹ ≠ 0 := fun k => inv_ne_zero (div_ne_zero (Int.cast_ne_zero.2 (c k).ne) two_ne_zero)
  have w571971 : ∀ y ∈ w351293 H, -y ∈ w351293 H := fun y ⟨ν, a, u⟩ =>
    ⟨-ν, by simpa using a, neg_mem u.1, fun i => by rw [map_neg, u.2, dotProduct_neg, Int.cast_neg]⟩
  have w160708 : ∀ i j, B H.L (w779527 (b j)) (((m i : ℂ) / 2)⁻¹ • w779527 (o i)) ∈ w351293 H := fun i j => by
    rw [map_smul]
    by_cases u : j = i
    · obtain ⟨h, v⟩ := v819051 σ (V i)
      rw [u, w558299 σ (c i) v, inv_smul_smul₀ (mt inv_eq_zero.2 (m0 i))]
      exact ⟨_, fun k => by have := (c i).w236842 (b k); rw [hb, single_one_dotProduct] at this; omega, v⟩
    rw [show B H.L (w779527 (b j)) (w779527 (o i)) = 0 from funext fun a => (w037214 a).trans (Int.cast_eq_zero.2 (by_contra fun r => by
      have w := H.w779923 _ _ _ r
      rw [(c i).v480196, hb, hb] at w
      rcases σ.base.2 a with t | t
      exacts [by simpa [w, u, Ne.symm u] using t i, by simpa [w, u, Ne.symm u] using t j])), smul_zero]
    exact ⟨0, by simp, zero_mem _, by simp⟩
  have w398810 : ∀ a, 0 < H.wt a ⬝ᵥ 1 → ∃ k, 0 < H.wt a ⬝ᵥ V k := fun a p => by
    by_contra! q
    obtain ⟨_, _, ν, d⟩ := σ.w672810 (v011509.w261365 p.ne')
    have z := (σ.base.2 a).resolve_right fun t => p.not_ge (Finset.sum_nonpos fun k _ => by simpa using t k)
    refine (d.two ▸ two_pos : 0 < H.wt a ⬝ᵥ ν).not_ge (Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (z k) ?_)
    have f1 := d.w628307 (V k)
    have f2 := (c k).w628307 ν
    rw [hb, single_one_dotProduct, Finset.sum_congr rfl fun a _ => mul_comm _ _, f1] at f2
    exact nonpos_of_mul_nonpos_right (f2 ▸ mul_nonpos_of_nonneg_of_nonpos d.v585129.le (q k)) (c k).v585129
  refine ⟨fun k => ((m k : ℂ) / 2)⁻¹ • w779527 (o k), ⟨σ, fun k ν h u => by simp [w440546 u.1, u.2, hb, Int.cast_smul_eq_zsmul],
    fun i j => v365672 _ _ ▸ w571971 _ (w160708 j i), fun a p => (w398810 a (by simpa using p)).imp fun k q => by
      simpa only [one_smul, Function.comp_apply] using w979259 (ε := 1) (c k) q one_ne_zero (by simp [hb])⟩, ⟨σ, fun k ν h u => by
        rw [map_smul, w440546 u.1, u.2, (c k).v480196, hb, smul_comm, Int.cast_smul_eq_zsmul]; simp, w160708, fun a p => ?_⟩⟩
  obtain ⟨a', u⟩ := v011509.w224517 σ a
  exact (w398810 a' (by simpa [v011509.w964868 u] using p)).imp fun k q => w979259 (c k).symm (by rwa [dotProduct_neg, ← v011509.w964868 u]) (m0 k) (by
    simp [(c k).v480196, hb])
theorem v469795 (σ : Std H) : ∃ (x : Fin N → w295602 N ℂ) (ψ : Fin N → w295602 N ℂ →ₗ[ℂ] ℂ) (v : Fin N → ℤ) (u : Fin N → Fin N → Fin N → ℤ),
    (∀ a, x a ∈ w617979 H ℂ {H.wt a} ∧ v a ≠ 0 ∧ w654880 ((2 * 4 ^ N) ^ N) 3 (v a) ∧ ∀ j, ψ a (x j) = if a = j then v a else 0) ∧
      ∀ i a j, w654880 ((2 * 4 ^ N) ^ N) 3 (u i a j) ∧ ψ a (B H.L (x i) (x j)) = u i a j := by
  choose b hb using σ.base.1
  obtain ⟨f, g, g'⟩ := w083519 σ hb
  obtain ⟨M, hM⟩ : ∃ M, M = w271790 H (w779527 ∘ b) ∪ w271790 H f := ⟨_, rfl⟩
  have K0 : 0 < (2 * 4 ^ N) ^ N := by positivity
  have w097175 : ∀ x ∈ M, x ∈ w351293 H ∨ ∀ y ∈ M, w496833 M ((2 * 4 ^ N) ^ N) (B H.L x y) := fun x u => by
    rcases hM ▸ u with (u | ⟨i, u⟩) | u | ⟨i, u⟩
    exacts [.inl u, .inr (g.v847465 g' hM u), .inl u, .inr (g'.v847465 g (hM.trans (Set.union_comm _ _)) u)]
  generalize (2 * 4 ^ N) ^ N = K at *
  have op : ∀ y ∈ M, ∀ {k x}, w496833 M k x → w496833 M (k * K) (B H.L x y) := fun y v _ _ => w496833.map ((B H.L).flip y).toAddMonoidHom fun x u =>
    (w097175 x u).elim (fun ⟨_, _, p⟩ => (w097175 y v).elim (fun ⟨_, _, q⟩ => (w071410 σ p.1 q.1).symm ▸ .zero _ : _ → w496833 M K (B H.L x y))
      fun q => v365672 x y ▸ (q x u).v480196) (· y v)
  have it : ∀ κ {k y}, w496833 M k y → ∃ z : ℤ, z.natAbs ≤ k * K ∧ v599770 H (b κ) y = z := fun κ k y a => by
    simpa [w532108, w951696] using ((op (w779527 (b κ)) (hM ▸ .inl (.inr ⟨_, .one κ⟩)) a).map (Pi.evalAddMonoidHom _ (b κ)) (M' := {1}) (k' := 1)
      fun x u => by
        by_cases z : x (b κ) = 0
        · exact show w496833 _ _ (x (b κ)) by rw [z]; exact .zero _
        rcases hM ▸ u with (⟨_, _, u⟩ | ⟨i, u⟩) | ⟨_, _, u⟩ | ⟨i, u⟩
        · exact (z (u.1 _ (by simp [hb]))).elim
        · have := g.ht u z
          cases u with
          | one k => exact .v122109 (by by_cases r : b κ = b k <;> simp_all)
          | w059037 => simp [hb] at this; omega
        · exact (z (u.1 _ (by simp [hb]))).elim
        · have := g'.ht u z
          simp [hb] at this; omega).int
  let q := Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans σ.rank)
  have : ∀ a, ∃ x ∈ M, (∀ z : H.wt a = 0, v405338 H (Pi.single (q ⟨a, z⟩) 1) x) ∧ (H.wt a ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ x = c • w779527 a) := fun a => by
    by_cases z : H.wt a = 0
    · obtain ⟨h, c⟩ := v819051 σ (Pi.single (q ⟨a, z⟩) 1)
      exact ⟨h, hM ▸ .inl (.inl ⟨_, fun k => by rw [Pi.single_apply]; split_ifs <;> simp, c⟩), fun _ => c, fun u => (u z).elim⟩
    rcases (v011509.w546576 (Λ := ⊤) σ a z trivial).lt_or_gt with p | p
    · obtain ⟨c, s, t⟩ := g'.v532100 ((H.wt a ⬝ᵥ 1).natAbs - 1) a (by simp only [Units.val_neg, Units.val_one]; omega)
      exact ⟨_, hM ▸ .inr (.inr ⟨_, t⟩), fun u => (z u).elim, fun _ => ⟨c, s, rfl⟩⟩
    · obtain ⟨c, s, t⟩ := g.v532100 ((H.wt a ⬝ᵥ 1).natAbs - 1) a (by simp only [Units.val_one]; omega)
      exact ⟨_, hM ▸ .inl (.inr ⟨_, t⟩), fun u => (z u).elim, fun _ => ⟨c, s, rfl⟩⟩
  choose x xM x0 x1 using this
  have xs : ∀ a, x a ∈ w617979 H ℂ {H.wt a} := fun a => (em (H.wt a = 0)).elim (fun z i r => (x0 a z).1 i (z ▸ r)) fun z =>
    let ⟨_, _, t⟩ := x1 a z; t ▸ Submodule.smul_mem _ _ (w127874 rfl)
  have a0 : ∀ i {w y}, y ∈ w617979 H ℂ {w} → w ≠ 0 → v599770 H i y = 0 := fun i w y u z => w257354 u i i (by simpa using z.symm)
  have : ∀ a, ∃ ψ : w295602 N ℂ →ₗ[ℂ] ℂ, ψ (x a) ≠ 0 ∧ (∀ j, a ≠ j → ψ (x j) = 0) ∧ ∀ y, w496833 M K y → ∃ z : ℤ, w654880 K 3 z ∧ ψ y = z := fun a => by
    by_cases z : H.wt a = 0
    · refine ⟨v599770 H (b (q ⟨a, z⟩)), by simp [(x0 a z).2, hb], fun j u => (em (H.wt j = 0)).elim (fun r => ?_) (a0 _ (xs j)), fun y u =>
        (it _ u).imp fun z r => ⟨r.1.trans ((sq K).ge.trans (Nat.pow_le_pow_right K0 (by omega))), r.2⟩⟩
      simp [(x0 j r).2, hb, u]
    obtain ⟨o, m, ν, c⟩ := σ.w672810 z
    obtain ⟨κ, r⟩ := Function.ne_iff.1 (show ν ≠ 0 from fun r => by simpa [r] using c.two)
    refine ⟨v599770 H (b κ) ∘ₗ (B H.L).flip (x o), ?_, fun j u => a0 _ (w294660 (S'' := {H.wt j + H.wt o}) (w257354 (xs j)) (xs o) (by
      rintro _ rfl _ rfl; rfl)) fun t => u (H.one _ _ (add_right_cancel (c.w224517.trans t.symm)) z), fun y u =>
        (it κ (op _ (xM o) u)).imp fun z r => ⟨r.1.trans (pow_three' K).ge, r.2⟩⟩
    obtain ⟨h, w⟩ := v819051 σ ν
    obtain ⟨c1, s1, t1⟩ := x1 a z
    obtain ⟨c2, s2, t2⟩ := x1 o c.v314753
    simpa [t1, t2, w558299 σ c w, w.2, hb, s1, s2, c.ne] using r
  choose ψ p1 p2 w042049 using this
  choose v v1 v2 using fun a => w042049 a _ ((w496833.v122109 (xM a)).le K0)
  choose u u1 using fun i a j => w042049 a _ (one_mul K ▸ op _ (xM j) (.v122109 (xM i)))
  refine ⟨x, ψ, v, u, fun a => ⟨xs a, fun z => p1 a (by simp [v2, z]), v1 a, fun j => ?_⟩, u1⟩
  split_ifs with r
  exacts [r ▸ v2 a, (p2 a j r).trans Int.cast_zero.symm]
theorem w102136 (σ : Std H) (s : N ≤ R) (h : 99 ≤ R) : ∃ H' : w555103 N l, H'.wt = H.wt ∧ Std H' ∧ Sc (w534253 R 4) H'.L ∧ ∃ β : w427199 N ℂ, IsUnit β ∧
    β ∈ w681938 H ℂ {0} ∧ ∀ x, β * ad H'.L ℂ x = ad H.L ℂ (β *ᵥ x) * β := by
  obtain ⟨x, ψ, v, u, p, q⟩ := v469795 σ
  have w109557 : ((∏ a, v a : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => (p a).2.1)
  obtain ⟨β, hβ⟩ : ∃ β : w427199 N ℂ, ∀ a, βᵀ a = ((∏ a, v a : ℤ) : ℂ) • x a := ⟨(of fun a => _)ᵀ, fun _ => rfl⟩
  have ev : ∀ a y, ψ a (β *ᵥ y) = (∏ a, v a : ℤ) * v a * y a := fun a y => by
    rw [← vecMul_transpose, vecMul_eq_sum]
    simp only [map_sum, map_smul, row, hβ, (p a).2.2.2, smul_eq_mul]
    simp [mul_comm]
  have v0 : ∀ a, ((∏ a, v a : ℤ) * v a : ℂ) ≠ 0 := fun a => mul_ne_zero w109557 (Int.cast_ne_zero.2 (p a).2.1)
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun y z t => funext fun a => mul_left_cancel₀ (v0 a) (by rw [← ev, ← ev, t])
  have sh : β ∈ w681938 H ℂ {0} := fun i j t => (congrFun (hβ j) i).trans (mul_eq_zero_of_right _ ((p j).1 i fun r => t (sub_eq_zero.2 r)))
  obtain ⟨L, e, hm⟩ := w380013.M.w280177 (L := H.L) un (c := fun i => of fun a j => u i a j * ∏ t ∈ Finset.univ.erase a, v t) fun i =>
    Matrix.ext fun a j => by
      obtain ⟨y, t⟩ := mulVec_surjective_iff_isUnit.2 un (B H.L (βᵀ i) (βᵀ j))
      refine Eq.trans (congrFun (congrArg β.mulVec (funext fun k => mul_left_cancel₀ (v0 k) ?_)) a) (congrFun t a)
      rw [← ev k y, t, hβ, hβ, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, (q i k j).2]
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply, eq_intCast, ← Finset.mul_prod_erase _ v (Finset.mem_univ k), smul_eq_mul, Int.cast_mul]
      ring
  obtain ⟨β', w674330⟩ := un.exists_right_inv
  have E : ∀ i, (Int.castRingHom ℂ).mapMatrix (L.c i) = β' * (ad H.L ℂ (βᵀ i) * β) := fun i => by
    rw [← w380013.M.w396084, show βᵀ i = β *ᵥ Pi.single i 1 from (mulVec_single_one β i).symm, ← hm, ← mul_assoc, mul_eq_one_comm.1 w674330, one_mul]
  have xs : ∀ i, βᵀ i ∈ w617979 H ℂ {H.wt i} := fun i => hβ i ▸ Submodule.smul_mem _ _ (p i).1
  have w029510 : β' ∈ w681938 H ℂ {0} := fun i j t => v011509.v174850.v308409 (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) w674330 i j (sub_ne_zero.1 t)
  refine ⟨⟨L, H.wt, fun i j k t => by_contra fun r => t (Int.cast_eq_zero.1 ((congrFun₂ (E i) k j).trans (w680974 (S'' := {H.wt i}) w029510
    (w680974 (S'' := {H.wt i}) (w257354 (xs i)) sh (by simp)) (by simp) k j fun o => r (sub_eq_iff_eq_add.1 o)))), H.one, fun i j t =>
      Submodule.mem_span_singleton.2 ⟨L.c i j j, funext fun a => ?_⟩⟩, rfl, ⟨fun z => ?_, fun i t => w380013.M.w022505 ?_, σ.base, σ.rank⟩,
    ⟨s.trans (w765902 h), fun i a j => ?_⟩, β, un, sh, hm⟩
  · have c : βᵀ i ∈ w757551 H := fun a r => xs i a (t ▸ r)
    have := congrFun₂ (E i) a j
    rw [w654254 c, ← w748279.2 fun a b r => w119687 σ c (sub_eq_zero.1 (not_not.1 (mt (sh a b) r))).symm, ← mul_assoc, mul_eq_one_comm.1 w674330, one_mul] at this
    by_cases r : a = j
    · simp [r, w380013.M.w396084]
    · simp [r, w380013.M.w396084, show L.c i a j = 0 from Int.cast_eq_zero.1 (this.trans (diagonal_apply_ne _ r))]
  · have := congrArg det (w380013.M.w584990 un hm)
    rw [det_mul, det_mul, det_transpose, show w825663 L ℂ = (Rat.castHom ℂ).mapMatrix (w825663 L ℚ) from Matrix.ext fun _ _ => by simp [w825663],
      ← RingHom.map_det, show (w825663 L ℚ).det = 0 from z, map_zero] at this
    have d := ((isUnit_iff_isUnit_det _).1 un).ne_zero
    exact mul_ne_zero (mul_ne_zero d (w451517 σ)) d this.symm
  · have c : βᵀ i = β i i • w779527 i := funext fun a => (em (a = i)).elim (fun r => by simp [r]) fun r => by
      simpa [r] using xs i a fun o => r (H.one i a (Eq.symm o) t).symm
    have := (SemiconjBy.pow_right (hm (Pi.single i 1)) 3).eq
    rw [mulVec_single_one, show β.col i = _ from c, w758509, smul_pow, (w507285 σ).1.w778835 i t, smul_zero, zero_mul, un.mul_right_eq_zero,
      w380013.M.w396084] at this
    rw [map_pow, map_zero, ← this, w380013.M.w396084]; rfl
  · have K : (2 * 4 ^ N) ^ N ≤ w534253 R 2 ^ 2 := by
      rw [w534253, ← pow_mul]
      exact (Nat.pow_le_pow_left ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) N)).trans (pow_succ' R N).ge) N).trans
        ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))
    have c : (Finset.univ.erase a).card ≤ R := (Finset.card_le_univ _).trans (by simpa using s)
    rw [Int.abs_eq_natAbs, Int.ofNat_le, show L.c i a j = _ from congrFun₂ (congrFun e i) a j]
    exact le_trans ((q i a j).1.mul (w662275 fun t => (p t).2.2.1)) ((Nat.pow_le_pow_left K _).trans ((pow_mul _ _ _).ge.trans
      (w619003 (e := 2) h (by nlinarith))))

end w399838.w476069
