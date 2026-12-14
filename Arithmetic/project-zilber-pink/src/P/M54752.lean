import P.M83302
import P.M66504
import P.M01072
import P.M29533

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace w399838.U
open w581521 w581521.v568754 w581521.w854751 MvPolynomial Set w399838.K
open w299695 (w981314)

theorem w712200 {R : ℕ} (b : w524132 R) : (v940888 0 b).v836415 20 ≤ A 1 R := by
  have k : ∀ j, (v940888 0 b).v836415 j ≤ ack 5 (R + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((v940888 0 b).v639272 j).trans_le ((ack_mono_right 4 i).trans_eq (ack_succ_succ 4 _).symm)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 19 ≤ R from le_trans (by decide) b)
  refine (k 20).trans ((ack_mono_right 5 ?_).trans_eq (ack_succ_succ 5 (r + 18)).symm)
  exact le_trans (by simp only [ack_two]; omega) (ack_mono_left (r + 18) (show 2 ≤ 6 by omega))
theorem w432122 (v : w579524) (ch : w832119) (fx : w299695.w409063) : w595331 := fun D C b c _ _ _ _ g N _ _ _ _ w312980 V w => by
  have B := (C.base 3 three_pos dvd_rfl).1
  have h := w043570 v B
  obtain ⟨d, d0, d1, d2, d3⟩ := w558391.w622782 (Γ := D.w499190 3) v.lv v.fr v.ho h.g1
  obtain ⟨k, w456038, -, w450000, w475049, -, w338389⟩ := N.bs
  refine ⟨?_, fun δ ⟨T, t, e⟩ => ?_⟩
  · obtain ⟨T, t, e⟩ := w
    obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, w232148 D.L D.y₀ (D.w499190 3) k f},
      ∀ B, w012146 D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    exact ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  obtain ⟨w247127, w187560, w850106⟩ := w312980 δ V ⟨{P | w299695.w042895 univ δ P ∧ ∀ y ∈ V, eval (C.θ 3 y) P = 0}, fun _ => And.left, Subset.antisymm
    (fun y u => ⟨(e.le u).1, fun P p => p.2 y u⟩) fun y u => e.ge ⟨u.1, fun f i G j => by
      obtain ⟨n, l, o⟩ := t f i
      obtain ⟨φ, ⟨a1, a2, a3⟩, a⟩ := d2 f n o
      obtain ⟨P, p1, p2⟩ := w338389 n (φ ^ k) ⟨pow_mem (w807794 v.nu a1 a3) k, w540123 a2 k⟩
      refine (mul_eq_zero.1 ((a y G j).trans (pow_eq_zero_iff w450000.ne' |>.1 ((p2 y u.1).trans (u.2 P ⟨⟨⟨n, l, p1⟩, fun _ => trivial⟩,
        fun x s => ?_⟩))))).resolve_right (pow_ne_zero _ (d0 y G j))
      obtain ⟨H, r⟩ := d1 x (e.le s).1
      exact (p2 x (e.le s).1).symm.trans (pow_eq_zero_iff w450000.ne' |>.2 ((a x H r).symm.trans
        (mul_eq_zero_of_left ((e.le s).2 f i H r) _)))⟩⟩
  have g' : w524132 (c δ + b) := g.trans le_add_self
  have : w219439 (v940888 0 g') k 0 := ⟨w456038.trans le_add_self⟩
  have : w219439 (v940888 0 g') (C.r 3) 0 := ⟨N.r.trans le_add_self⟩
  have : w219439 (v940888 0 g') (c δ) 0 := ⟨le_self_add⟩
  have z : k * (1 + (v940888 0 g').v836415 2 ^ w056784.A.w219224 (Fintype.card (Fin (C.r 3)))) ≤ A 1 (c δ + b) := by
    rw [w056784.A.w219224]
    exact (o097893 (v940888 0 g') _ 20).trans (w712200 g')
  unfold v005280 w061664 w316019 dim v043199 w989219
  rw [show v556251 D.L D.y₀ (w499190 D.L D.y₀ 3) = _ from h.e]
  refine ⟨w247127, (Nat.cast_le.1 w187560).trans ((o097893 (v940888 0 g') _ 20).trans (w712200 g')), fun W o => ⟨W, ?_, ⟨o.1, subset_rfl⟩, fun _ u _ => u.2⟩⟩
  obtain ⟨𝒢, w087246, w105579⟩ := w056784.A.w145985 fx B.model o.1 (ω := (v940888 0 g').v836415 2) (o097893 _ _ _) fun i => let ⟨_, P, a, p⟩ := w850106 W o i
    ⟨P, p.1, w313887.w724932 p.2.1 ((Nat.cast_le.1 a).trans (o097893 _ _ _)), p.2.2⟩
  refine ⟨{f | (∃ n ≤ A 1 (c δ + b), w232148 D.L D.y₀ (D.w499190 3) n f) ∧ ∀ y ∈ W, ∀ G, w012146 D.L D.y₀ y G → f G = 0},
    fun _ => And.left, Subset.antisymm (fun y u => ⟨(w105579.le u).1, fun f p => p.2 y u⟩) fun y u => w105579.ge ⟨u.1, fun P p => ?_⟩⟩
  obtain ⟨⟨n, l, m⟩, -⟩ := w087246 P p
  obtain ⟨S, s1, s2⟩ := B.model.w344779 y u.1
  have x : ∀ y, eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) = (∏ i ∈ S, C.θ 3 y i) * eval (C.θ 3 y) P := fun y => by simp
  have a : w403676 D (D.w499190 3) (k * (1 + n)) fun y => eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) := fun γ i y j => by
    have := (IsHomogeneous.prod S X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul m
    rw [← Finset.card_eq_sum_ones, N.one S s1] at this
    rw [pow_mul, ← w615984 this]
    exact congrArg (eval · _) (funext fun l => (w475049 l).2 γ i y j)
  obtain ⟨f, f1, f2⟩ := d3 _ _ (w271985 B.w499379 _).1 a (w558391.w013419 v.lv ch v.nu three_pos B s1 (w271985 B.w499379 P).2 a x)
  obtain ⟨G, j⟩ := d1 y u.1
  have := u.2 f ⟨⟨_, (Nat.mul_le_mul_left k (Nat.add_le_add_left l 1)).trans z, f1⟩, fun t i H r => by
    rw [f2 t H r, x, (w105579.le i).2 P p, mul_zero, zero_div]⟩ G j
  rw [f2 y G j, x, div_eq_zero_iff, mul_eq_zero] at this
  exact (this.resolve_right (pow_ne_zero _ (d0 y G j))).resolve_left s2

end w399838.U
