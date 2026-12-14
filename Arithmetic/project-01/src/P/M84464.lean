import P.M61986
import P.M41489
import P.M14994
set_option autoImplicit false

open MvPolynomial Matrix w249175.P.w617209 in
open w955610 (w001567 v818239 v896959) in
open w740347 (v987712) in
theorem w249175.P.w524954 (w755921 : w438756.w660818) (he : w249175.v931748) (hk : w249175.w678707) (ql : w249175.v675595) (mod : w249175.v824674) (w309444 : w249175.w741569) : w249175.w949863 := by
  intro ι T D _ _ _ k R β x ξ τ m g k₁ _ F κ ω w945333 w821864 hF dg w807418 lo
  classical
  obtain ⟨L, G, E, -⟩ := mod ι T D k R β x ξ τ m
  obtain ⟨w914363, up⟩ := w309444 ι T D k R β x ξ τ m L G E
  obtain ⟨l1, -, w079641⟩ := m.le
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card ι = M + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have n1 : 1 ≤ M := by omega
  have w570428 : M + 4 ≤ κ := by omega
  have w074350 : β ≤ κ := by omega
  have w809400 : 2 ≤ κ := by omega
  obtain ⟨ε⟩ : Nonempty (ι ≃ Fin (M + 1)) := ⟨Fintype.equivFinOfCardEq hM⟩
  obtain ⟨A, hA⟩ : ∃ A : (ι → Q) ≃ₗ[Q] Fin (M + 1) → Q, ∀ v, A v = g v ∘ ε.symm := ⟨g.trans (LinearEquiv.funCongrLeft Q Q ε.symm), fun _ => rfl⟩
  have hh : ∀ z : Fin (M + 1) → Q, v818239 z = ht z := fun z =>
    (w955610.w466653 (v896959.gen z) fun i => ⟨z i, v896959.w551681 z i⟩).trans (he _ _ (algebraMap (v896959.gen z).F Q) fun i => ⟨z i, v896959.w551681 z i⟩).symm
  obtain ⟨F', f1, f2, w207706⟩ := w996675 ε (y := fun a => g (x a)) w821864 hF
  simp only [← hA] at f2
  replace f2 : ∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, v987712 F' (c • A (x a)) = (c ^ 4 * c') • A (x (2 • a)) := f2
  have w253539 : ∀ a, A (x a) ≠ 0 := fun a => A.map_ne_zero_iff.2 (E.w778835.ne a)
  obtain ⟨p1, p2, w042049⟩ := w455305 A m.w455305
  obtain ⟨I, hI, v⟩ : ∃ I : Ideal (w740347.w387038 M Q), w955610.Hom I ∧ ∀ P, P ∈ I ↔ w929671 (A ∘ x) P :=
    ⟨w740347.v035323.w684590 (Set.range (A ∘ x)), w740347.v035323.w061940 _, fun P => w740347.v035323.w069638.trans Set.forall_mem_range⟩
  have w802905 : ∀ a (c : Q), I ≤ w001567 Q (c • A (x a)) := fun a c P b => (v P).1 b a c
  have w538570 : ∀ z, (∀ P ∈ I, P.totalDegree ≤ κ → eval z P = 0) → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h =>
    v036057 A m.cut 0 z fun P a b => h P ((v P).2 a) (b.totalDegree_le.trans w074350)
  have w179563 : ∀ z, I ≤ w001567 Q z → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h => w538570 z fun P a _ => h a
  have li : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0 := fun P a => p2 P ((v P).1 a)
  have pr : I.IsPrime := ⟨fun t => X_ne_zero 0 (li _ (t.ge trivial) (isHomogeneous_X _ _)), fun a => by simp only [v] at a ⊢; exact p1 _ _ a⟩
  obtain ⟨d, d0, w293545⟩ := w136503 hI n1 li fun P a => (v P).2 fun z c => a _ (w802905 z c)
  have nd : ∀ z : w858682.w480226 M, I ≤ w001567 Q z → v987712 F' z = 0 → z = 0 := fun z h u => by
    obtain ⟨a, c, rfl⟩ := w179563 z h
    obtain ⟨c', c0, e⟩ := f2 a
    rw [e, smul_eq_zero, mul_eq_zero] at u
    rw [(pow_eq_zero_iff four_ne_zero).1 ((u.resolve_right (w253539 _)).resolve_right c0), zero_smul]
  obtain ⟨S, rfl, rfl⟩ : ∃ S : w438756.w886607 M d 4, S.I = I ∧ S.F = F' := ⟨⟨by decide, d0, I, pr, hI, w293545, F', f1, fun P a => (v _).2 fun z c => by
    obtain ⟨c', -, e⟩ := f2 z
    exact (aeval_bind₁ (c • A (x z)) F' P).trans ((congrArg (aeval · P) (e c)).trans (w802905 _ _ a)), nd⟩, rfl, rfl⟩
  have w382937 : S.w892880 := ⟨li, fun L _ _ x φ V hx t _ b _ a m => by
    obtain ⟨n, c, c1, c2⟩ := w249175.P.w617209.v432864 (b a m)
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 (t.ge (IntermediateField.mem_top (x := a)))
    by_cases w828684 : aeval x Q = 0
    · rw [w828684, div_zero]; exact zero_mem _
    obtain ⟨T, t1, t2⟩ := w042049 P Q n c (fun u => w828684 (hx.ge ((v Q).2 u))) c1 ((v _).1 (hx.le (by
      rw [w001567, RingHom.mem_ker, ← zero_mul (aeval x Q ^ n), ← c2, add_mul, Finset.sum_mul, ← mul_pow, div_mul_cancel₀ _ w828684]
      simp only [map_add, map_pow, map_sum, map_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← pow_mul_pow_sub (aeval x Q) i.2.le, mul_assoc (aeval x (c i)) ((_ / _) ^ _), ← mul_assoc ((_ / _) ^ i.1), ← mul_pow,
        div_mul_cancel₀ _ w828684, ← mul_assoc])))
    rw [(div_eq_iff w828684).2 (show _ = aeval x T * _ by simpa [sub_eq_zero] using RingHom.mem_ker.1 (hx.ge ((v _).2 t2)))]
    exact w740347.v514832.w091946 t1 x⟩
  let π : w438756.v139598 := ⟨⟨k₁, inferInstance⟩, ω, w617209.v122109 k₁ dg⟩
  have H := @w755921 π M d 4 κ S w809400
  generalize ack 7 κ = B at H w807418 lo ⊢
  have s : ∀ a {c : Q}, c ≠ 0 → ∀ l : ℕ, w438756.w812906 (v987712 S.F) 4 l (c • A (x a)) ↔ l * w626589 (ht ∘ x) a ≤ ω := fun a c c0 l => by
    rw [← v276258 A hk ql w914363 up f2 a c0 l ω]
    exact exists_congr fun C => forall_congr' fun n => (congrArg (fun t => (l : ℝ) * t ≤ ω * (4 : ℕ) ^ n + C) (hh _)).to_iff
  have pt : ∀ a (l : ℕ), w878349 k₁ (g (x a)) → l * w626589 (ht ∘ x) a ≤ ω → ∃ c ≠ (0 : Q), c • A (x a) ∈ S.P l := fun a l ⟨y, hy, c, c0, e⟩ h =>
    ⟨c⁻¹, inv_ne_zero c0, smul_ne_zero (inv_ne_zero c0) (w253539 a), w802905 _ _, fun j => ⟨⟨_, hy (ε.symm j)⟩, by
      rw [hA, e]
      exact inv_mul_cancel_left₀ c0 _⟩, (s a (inv_ne_zero c0) l).2 h⟩
  obtain ⟨u, u0, hu⟩ := H ⟨w570428, fun z h => by obtain ⟨a, c, rfl⟩ := w538570 z h; exact w802905 a c, fun z a => ⟨1, by
      rw [one_smul]
      exact ⟨mt (nd z a.2.1) a.1, w740347.w886707.w623717 S.maps a.2.1, fun j => ⟨⟨_, w207706 z (fun i => (a.2.2.1 i).elim fun q e => e ▸ q.2) j⟩, rfl⟩, w438756.w812906.v665726⟩⟩,
    fun P ⟨a, e, b, c⟩ => by
      by_contra! n
      have sc : ∀ (t : Q) z, eval (t • z) P = t ^ e * eval z P := fun t z => w740347.v035323.w615984 c t z
      refine a ((v P).2 fun z t => (sc t _).trans (mul_eq_zero_of_right _ (den A E.w778835.ne w807418 b c (fun w o => ?_) z)))
      obtain ⟨t, t0, h⟩ := pt w B o.1 o.2
      exact (mul_eq_zero.1 ((sc t _).symm.trans (n _ h))).resolve_left (pow_ne_zero _ t0), dg⟩ w382937 fun z a => by
    obtain ⟨b, c, rfl⟩ := w179563 z a.2.1
    have c0 := left_ne_zero_of_smul a.1
    rw [one_mulVec, w955610.w148100 _ c0, hh, hA, w617209.v382633 hk]
    exact lo b (by simpa only [Nat.cast_one, one_mul] using (s b c0 1).1 a.2.2.2)
  obtain ⟨g', hg⟩ := v037707 A hk ε u0
  refine ⟨g', fun a o h => ?_⟩
  obtain ⟨c, c0, w⟩ := pt a 1 o (by rwa [Nat.cast_one, one_mul])
  rw [hg _ c c0, ← hh]
  exact hu _ w
