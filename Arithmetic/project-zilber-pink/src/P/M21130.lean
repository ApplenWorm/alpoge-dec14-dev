import P.M94854
import P.M86607
import P.M23623
import P.M73960
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
section
variable {n l : ℕ} {H : w692049.w555103 n l} {Λ : w476069.v574918 l}
end
section
variable {p n : ℕ} (e : Loc p)
variable {e} {g g' : w427199 n e.K}
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {P : w300491 e}
omit [Fact p.Prime] in
theorem w472280 (grp : w843167) (red : w450873) (w042884 : w030203) (w165869 : w507043) (w763651 : w937554) : w982080 := fun D C g w996693 => by
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, red⟩ := red D C g w996693
  obtain ⟨w915672, -, w042884⟩ := w042884 D C g w996693
  obtain ⟨w905775, -, w165869⟩ := w165869 D C g w996693
  refine ⟨c1 + c2 + w915672 + w905775 + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, w513058, w391106, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, w080042⟩ := red p e eg (by omega)
  obtain ⟨n1, w570428⟩ := w042884 p e eg (by omega)
  replace w165869 := w165869 p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at w165869
  have σ := e.hH.1
  have w136914 : ∀ a ∈ e.w611110, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.w611110, v035323 (P.v475459 η) P → ∃! j, j ∈ w476069.G e.H ⊤ ⊤ ∧ w625294 (P.v475459 η) (P.v099498 j) := fun η a r =>
    let ⟨_, m, _⟩ := (w570428 _ _ _ m0).2.2.1 η a
    ((w570428 _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, v568754 P η j → v568754 P η' j' → v568754 P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, w734951 (P := P) _ _ ▸ w943848 (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, v568754 P η j → v568754 P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.v761929 P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := w391106
    exact ⟨w513058.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [w734951, w734951, w136914 _ s'.1, w560685] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (w080042 _ _ _ _ a).1 _ m
    obtain ⟨k, -, w456038, w475049⟩ := (w080042 _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (w475049 ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [w475049, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.v569334 (w763651 D _ w996693 e.w641148).1 u e2, w410623, Matrix.one_mul, show (P.v475459 _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (w136914 _ s'.1), Matrix.mul_one]
  · have hγ := w892388 (e := e) w513058
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (w570428 _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((w570428 _ _ _ m).2.2.2.2.1 _ _ _ ((w570428 _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have w215264 : j ∈ w476069.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (w790433 σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (w790433 σ hW).1
    have w266638 : j.map e.σ = j := by
      have h1 := ((((w165869 _).2 _ (((w165869 P).2 _ w391106).2.1 η s.1)).1 _ _ (((w165869 P).2 _ w391106).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [w734951, w734951, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, w136914 _ hγ, Matrix.mul_one,
        show ((P.v475459 γ).v099498 _).v475459 γ⁻¹ = ((P.v475459 γ).v475459 γ⁻¹).v099498 _ from rfl, w734951, w136914 _ hγ, w560685] at h2
      exact un ⟨s.1, w303071 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have w857491 : ∀ m : ℕ, v568754 P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ w476069.G e.H ⊤ e.W.toSubring, e.I g := fun g h => w476069.w740360 (e.v224196 (by omega)) h
    obtain ⟨f, hf⟩ := e.v500975 e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have w334453 : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) w266638)
    have h3 := Loc.S.mul (I _ (w790433 σ (pow_mem w215264 i'.1)).1) (hf _ _ ((I j w215264).pow _) ((I j w215264).pow _) (w334453 _) (w334453 _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (w790433 σ (pow_mem w215264 i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨w215264, w266638, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), w857491 m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [w266638] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (w790433 σ w215264).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'
end w581521.w380013
