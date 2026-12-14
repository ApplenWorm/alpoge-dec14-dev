import P.M13821
import P.M99085

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w474055
open Set w581521.v568754 w581521.w234091 w581521.w234091.w544874
open w581521.w964983 (w488775)

variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {k l : ℕ} {f g : w295602 D.n ℝ → ℂ}
variable (Γ k f) in
def w418122 : Prop := f ∈ w457948 D ∧ w403676 D Γ k f ∧ w488775 D k f
theorem w418122.mul (a : w418122 Γ k f) (b : w418122 Γ l g) : w418122 Γ (k + l) (f * g) := by
  obtain ⟨C, c⟩ := w507898.1 a.2.2
  obtain ⟨C', c'⟩ := w507898.1 b.2.2
  refine ⟨mul_mem a.1 b.1, fun γ u y v => ?_, w507898.2 ⟨C * C', fun y v => ?_⟩⟩
  · rw [Pi.mul_apply, a.2.1 γ u y v, b.2.1 γ u y v, Pi.mul_apply, pow_add, mul_mul_mul_comm]
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem w418122.pow (a : w418122 Γ k f) (n : ℕ) : w418122 Γ (k * n) (f ^ n) := by
  induction n with
  | zero => exact ⟨pow_mem a.1 0, fun _ _ _ _ => by simp, 1, fun _ _ => by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul a
variable (Γ) in
structure w889322 where
  k : ℕ
  ι : Type
  [fin : Finite ι]
  u : ι → w295602 D.n ℝ → ℂ
  pos : 0 < k
  w590779 : ∀ i, w418122 Γ k (u i)
attribute [instance] w889322.fin
def w889322.v005649 (F : w889322 Γ) : Prop := ∀ y ∈ D.X, ∃ i, F.u i y ≠ 0
theorem v456095 (v : w579524) (s : w967127) (ar : v724242 D.L D.y₀ Γ) : ∃ F : w889322 Γ, F.v005649 := by
  have h := w441847 v ar
  obtain ⟨_, ⟨F, rfl⟩, m⟩ := h.n.wf (range fun F : w889322 Γ => {x ∈ D.X | ∀ f ∈ range F.u, f x = 0})
    ⟨_, ⟨1, Empty, Empty.elim, one_pos, fun i => i.elim⟩, rfl⟩ (by
      rintro _ ⟨F, rfl⟩
      exact ⟨_, range_subset_iff.2 fun i => ⟨F.k, (F.w590779 i).1.1, (F.w590779 i).2⟩, rfl⟩)
  refine ⟨F, fun x u => by_contra fun n => ?_⟩
  obtain ⟨a, b⟩ := s D Γ h.g1
  obtain ⟨Q, -, e, e0, b⟩ := b x u
  obtain ⟨w747348, w583709⟩ := b _ (w605324 1)
  obtain ⟨j, w271445, c1, c2⟩ := ((Filter.eventually_gt_atTop 0).and ((w583709 one_ne_zero).and
    ((Filter.tendsto_id.const_mul_atTop' e0).eventually (a _ w747348)))).exists
  have w := mul_pos e0 w271445
  refine pow_ne_zero F.k c1 ((m ⟨⟨F.k * (e * j), Option F.ι, fun o => o.elim (_ ^ F.k) fun i => F.u i ^ (e * j), mul_pos F.pos w, fun o => ?_⟩, rfl⟩
    (fun y t => ⟨t.1, forall_mem_range.2 fun i => pow_eq_zero_iff w.ne' |>.1 (t.2 _ ⟨some i, rfl⟩)⟩)
    ⟨u, forall_mem_range.2 fun i => by_contra fun z => n ⟨i, z⟩⟩).2 _ ⟨none, rfl⟩)
  cases o
  exacts [mul_comm F.k _ ▸ w418122.pow ⟨c2.1, c2.2.1, c2.2.2.1⟩ _, (F.w590779 _).pow _]

theorem w074208 : w205176 := fun v s D Γ ar => by
  obtain ⟨E, e, h⟩ := v592540 D D
  obtain ⟨Δ, g, w376235⟩ := w255969 h v ar ar
  have b := w441847 v w376235
  have g1 := (w441847 v ar).g1
  let Z : w889322 Γ → Set (w295602 E.n ℝ) := fun F => {z | ∃ x ∈ D.X, ∃ y ∈ D.X, z = w426023 e x y ∧ ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y}
  have mZ : ∀ F x y, w426023 e x y ∈ Z F → ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y := fun F x y ⟨x', _, y', _, q, r⟩ => by
    obtain ⟨rfl, rfl⟩ := (w299174 (Z := {x'}) (V := {y'})).1 ⟨x', rfl, y', rfl, q⟩
    exact r
  obtain ⟨_, ⟨F, ne, rfl⟩, m⟩ := b.n.wf (Z '' {F | F.v005649}) (Nonempty.image Z (v456095 v s ar)) (by
    rintro _ ⟨F, -, rfl⟩
    refine (b.cl _).2 ⟨v805736.w446365.w844588.2 ⟨fun _ ⟨x, s, y, t, k, _⟩ => k ▸ (w719340 h x y).2 ⟨s, t⟩, fun p t n => ?_⟩,
      w341202.2 fun γ m _ ⟨x, s, y, t, k, r⟩ => ?_⟩
    · obtain ⟨x, y, rfl⟩ := w133794 e p
      obtain ⟨i, j, n⟩ : ∃ i j, F.u i x * F.u j y ≠ F.u j x * F.u i y := by
        by_contra! z
        exact n ⟨x, ((w719340 h x y).1 t).1, y, ((w719340 h x y).1 t).2, rfl, z⟩
      refine ⟨_, (w457948 E).sub_mem ((w457948 E).mul_mem (w397338 h v.ch (F.w590779 i).1) (w971959 h v.ch (F.w590779 j).1))
        ((w457948 E).mul_mem (w397338 h v.ch (F.w590779 j).1) (w971959 h v.ch (F.w590779 i).1)), ?_, fun _ ⟨x, _, y, _, k, r⟩ => ?_⟩
      · simpa only [Pi.sub_apply, Pi.mul_apply, w243096, w878830, sub_ne_zero] using n
      · simp only [k, Pi.sub_apply, Pi.mul_apply, w243096, w878830, r i j, sub_self]
    obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    refine ⟨_, w893910 v.lv (g1 i) s, _, w893910 v.lv (g1 j) t, k ▸ w055416 _ _ _ _, fun p q => ?_⟩
    rw [(F.w590779 p).2.1 α i x s, (F.w590779 q).2.1 α i x s, (F.w590779 p).2.1 β j y t, (F.w590779 q).2.1 β j y t, mul_mul_mul_comm, r, mul_mul_mul_comm])
  obtain ⟨r, ⟨q⟩⟩ := Finite.exists_equiv_fin F.ι
  refine ⟨r, F.k, fun y i => F.u (q.symm i) y, ⟨fun i => ⟨(F.w590779 _).1, (F.w590779 _).2.1⟩, fun y u z => (ne y u).elim fun i n => n (by
    simpa using congrFun z (q i)), fun x s y t ⟨c, _, p⟩ => by_contra fun n => ?_⟩, fun i => (F.w590779 _).2.2⟩
  obtain ⟨f, w085608, f1, f2⟩ := (v.w603763 D Γ g1).2.2 y t {x} (singleton_subset_iff.2 s) (finite_singleton x) n
  obtain ⟨l, w207706⟩ := id w085608
  let G : w889322 Γ := ⟨F.k * l + F.k, Option F.ι × F.ι, fun o => (o.1.elim (f ^ F.k) fun i => F.u i ^ l) * F.u o.2, Nat.add_pos_right _ F.pos,
    fun ⟨o, j⟩ => w418122.mul (by
      cases o
      exacts [mul_comm F.k l ▸ w418122.pow ⟨(v.w603763 D Γ g1).1 w085608, w207706.2⟩ _, (F.w590779 _).pow _]) (F.w590779 j)⟩
  have nz : ∀ {i y}, F.u i y ≠ 0 → F.u i y ^ l * F.u i y ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ z) z
  have key := mZ G x y (m ⟨G, fun y u => (ne y u).elim fun i z => ⟨(some i, i), nz z⟩, rfl⟩ (fun _ ⟨x, s, y, t, k, w⟩ => ⟨x, s, y, t, k, fun i j => by
    obtain ⟨a, a0⟩ := ne x s
    obtain ⟨b, w277002⟩ := ne y t
    have w247127 : F.u a x ^ l * F.u a x * (F.u b y ^ l * F.u b y) = _ * (F.u a y ^ l * F.u a y) := w (some a, a) (some b, b)
    have w187560 : F.u a x ^ l * F.u i x * (F.u a y ^ l * F.u j y) = F.u a x ^ l * F.u j x * (F.u a y ^ l * F.u i y) := w (some a, i) (some a, j)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l a0) (left_ne_zero_of_mul (right_ne_zero_of_mul (w247127 ▸ mul_ne_zero (nz a0) (nz w277002))))) ?_
    rw [mul_mul_mul_comm, w187560, mul_mul_mul_comm]⟩) ⟨x, s, y, t, rfl, fun i j => by
    have p : ∀ i, F.u i y = c * F.u i x := fun i => by simpa using congrFun p (q i)
    rw [p i, p j]; ring⟩)
  obtain ⟨a, a0⟩ := ne x s
  obtain ⟨j, w271445⟩ := ne y t
  have w : F.u a x ^ l * F.u a x * (f y ^ F.k * F.u j y) = f x ^ F.k * F.u j x * _ := key (some a, a) (none, j)
  rw [f2 x rfl, zero_pow F.pos.ne', zero_mul, zero_mul] at w
  exact mul_ne_zero (nz a0) (mul_ne_zero (pow_ne_zero _ f1) w271445) w

end w581521.v405338.w474055
