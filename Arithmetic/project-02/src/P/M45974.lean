import P.M51597
import P.M78578
import P.M38311
import P.M31025

namespace w439130.w902588.v262029

open Module v581810
open scoped Classical

set_option linter.unusedVariables false

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def w704041 (n : ℤ) (P : w877358 k F) (z : F) (e : ℕ → F) : Prop := ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
  ((n = 1 ∧ j = 0 ∧ e j = 0) ∨ ∀ i, v325187 X n z P (w571971 i) (e j) = if i = j then 1 else 0)

def w116162 (n : ℤ) (a : Derivation ℤ F F) (D : Finset (w877358 k F)) (z : w877358 k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, w704041 X n P (z P) (e P)) ∧ w638679 X n a D z N e q τ

variable [w030724 k F]

theorem w866087 (cl : w325526) (co : w186646) (X : Frame k F) {P : w877358 k F} {z : F} (hz : P.v121985 z = 1)
    (n i l : ℤ) : v325187 X n z P i (z ^ l * X.D z ^ n) = if i = l then 1 else 0 := by
  rw [v325187, mul_div_assoc, div_self (zpow_ne_zero n (X.w489988 cl.w041664 cl.w348956 cl.w302471 P hz)),
    (co k F X P z hz).2.2.1, ← (algebraMap k F).map_one, (co k F X P z hz).2.2.2.1]
  simp only [sub_eq_zero]

theorem w725036 (cl : w325526) (co : w186646) {P : w877358 k F} {z : F} (hz : P.v121985 z = 1) : ∃ e, w704041 X 1 P z e := by
  have : ∀ j : ℕ, ∃ f, f ∈ X.R 1 (Finsupp.single P (((j + 1 : ℕ) : ℤ) + 1)) ∧
      ∀ i, v325187 X 1 z P (w571971 i) f = if i = j + 1 then 1 else 0 := fun j => by
    obtain ⟨f, f1, f2⟩ := (cl.w055158 k F X X.K {P} fun _ => z ^ w571971 (j + 1) * X.D z ^ (1 : ℤ)).2 fun q hq => by
      obtain ⟨c, rfl⟩ := cl.w596665 k F q fun Q => by simpa using (w183966 cl).1 hq Q
      have := w866087 cl co X hz 1 (-1) (w571971 (j + 1))
      rw [if_neg (by rw [w571971]; omega), v325187, zpow_one] at this
      rw [Finset.sum_singleton, mul_comm, (cl.w848692 k F X P _ 0 c).2, (co k F X P z hz).2.2.2.2.2.2.2.2.2,
        zpow_one, this, mul_zero]
    have h : ∀ l < 0, v325187 X 1 z P l f = if l = w571971 (j + 1) then 1 else 0 := fun l hl => by
      have := (w572447 X co hz 1 0 _).1 (by simpa only [zero_sub, one_mul] using f1 P (by simp)) l hl
      rwa [← w399998 X co hz, map_sub, sub_eq_zero, w399998, w399998, w866087 cl co X hz] at this
    refine ⟨f, (w183966 cl).2 fun Q => ?_, fun i => ?_⟩
    · by_cases c : Q = P
      · subst c
        refine (w572447 X co hz 1 _ _).2 fun l hl => ?_
        rw [Finsupp.single_eq_same] at hl
        rw [h l (by omega), if_neg (by rw [w571971]; omega)]
      · simpa [Finsupp.single_eq_of_ne c] using f2 Q (by simpa using c)
    · rw [h _ (by rw [w571971]; omega)]
      simp only [w571971, neg_inj, add_left_inj, Nat.cast_inj]
  choose e e1 e2 using this
  refine ⟨fun j => j.casesOn 0 e, ?_⟩
  rintro (_ | j)
  exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (e2 j)⟩]

theorem w192487 (cl : w325526) (co : w186646) {n : ℤ} {z : w877358 k F → F} (hz : ∀ P : w877358 k F, P.v121985 (z P) = 1)
    {P : w877358 k F} {e : ℕ → F} (he : w704041 X n P (z P) e) (j : ℕ) (Q : w877358 k F) (i : ℕ) :
    v325187 X n (z Q) Q (w571971 i) (e (j + 1)) = if P = Q ∧ j + 1 = i then 1 else 0 := by
  by_cases c : Q = P
  · simp [c, (he (j + 1)).2.resolve_left (by simp), eq_comm]
  · rw [if_neg fun h => c h.1.symm]
    exact (w572447 X co (hz Q) n 0 _).1 (by simpa [Finsupp.single_eq_of_ne c] using (w183966 cl).1 (he (j + 1)).1 Q) _
      (by rw [w571971]; omega)

theorem w128918 (cl : w325526) (co : w186646) (la : w348560) (lo : w089938) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} {D : Finset (w877358 k F)} {z : w877358 k F → F} {N : ℕ} {e : w877358 k F → ℕ → F}
    {q : Fin r → F} (ha : w076961 d a) (hp : w071360 a D z N) (he : ∀ P ∈ D, w704041 X 1 P (z P) (e P))
    (hq : Submodule.span k (Set.range q) = X.R 1 0) : ∃ τ, w638679 X 1 a D z N e q τ := by
  have : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j = v056009 X 1 a (q i) -
      ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X 1 (z x) x (w571971 j) (v056009 X 1 a (q i)) • e x j := fun i => by
    have w343542 : ∀ P : w877358 k F, P.v494659 (0 - 1 * X.K P) (q i) := fun P => by
      simpa using (w183966 cl).1 (hq.le (Submodule.subset_span ⟨i, rfl⟩)) P
    have off : ∀ (P : w877358 k F) (c : w877358 k F → ℕ → k), P.v494659 (0 - 1 * X.K P)
        (∑ x ∈ D.erase P, ∑ j ∈ Finset.range N, c x j • e x j) := fun P c =>
      P.w479887 cl.w252861 _ _ _ fun x hx => P.w479887 cl.w252861 _ _ _ fun j _ => w600473 cl _ (by
        simpa [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx).symm] using
          (w183966 cl).1 (he x (Finset.mem_of_mem_erase hx) j).1 P)
    refine (Submodule.mem_span_range_iff_exists_fun k).1 (hq.ge ((w183966 cl).2 fun P => ?_))
    by_cases c : P ∈ D
    · have w617143 := (hp.1 P c).1
      have d0 := X.w489988 cl.w041664 cl.w348956 cl.w302471 P w617143
      have w575353 : v325187 X 1 (z P) P (w571971 0) (v056009 X 1 a (q i)) = 0 := by
        obtain ⟨a1, -, -, -, w531508, w142267, -, -, w595379, -⟩ := co k F X P _ w617143
        have h1 := (((lo k F X d _ (w939697 (X := X) ha (-(a (z P) / X.D (z P))))).2 P _ w617143).2.1
          (Or.inl (by simp [d0])) _).1 ((w595379 1 0 _).1 (w343542 P))
        rw [v325187, ((la k F X).2.2.2 d a ha).2 1 _ _ d0]
        generalize q i / X.D (z P) ^ (1 : ℤ) = h at h1
        rw [show a h + ((1 : ℤ) : F) * (X.D (a (z P)) / X.D (z P)) * h =
          (a + v048733 X (-(a (z P) / X.D (z P)))) h + X.D (a (z P) * h) / X.D (z P) by simp; ring, a1, w142267,
          (w531508 _ _).1 h1 _ (by decide)]
        simp [w571971]
      rw [← Finset.add_sum_erase _ _ c, ← sub_sub]
      refine P.w305260 cl.w633397 cl.w252861 ((w572447 X co w617143 1 0 _).2 fun l hl => ?_) (off P _)
      obtain ⟨i', rfl⟩ : ∃ i', l = w571971 i' := ⟨(-l - 1).toNat, by rw [w571971]; omega⟩
      rw [← w399998 X co w617143, map_sub, map_sum, Finset.sum_congr rfl
        (g := fun j => if i' = j then v325187 X 1 (z P) P (w571971 j) (v056009 X 1 a (q i)) else 0) fun j _ => by
          rcases (he P c j).2 with ⟨-, rfl, -⟩ | h
          exacts [by simp [w575353], by simp [w399998, h]], Finset.sum_ite_eq, w399998]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        refine (w572447 X co w617143 1 (-N) _).1 (P.w826404 (by omega)
          ((((lo k F X d a ha).2 P _ w617143).1 N (hp.1 P c).2 _ _ (w343542 P)).2 1)) _ ?_
        rw [Finset.mem_range] at h
        rw [w571971]
        omega
    · refine P.w305260 cl.w633397 cl.w252861 ?_ (Finset.erase_eq_of_notMem c ▸ off P _)
      simpa using (((lo k F X d a ha).2 P _ (P.w768506 cl.w477299)).2.1 (hp.2 P c) _).2 1 (by simpa using w343542 P)
  choose m hm using this
  exact ⟨_, Matrix.of m, fun i => eq_add_of_sub_eq (hm i).symm, rfl⟩

end

def w465129 : Prop := w843312 fun k F _ _ _ _ X => ∀ f (D : Finset (w877358 k F)) z N, D.Nonempty →
  w071360 (v048733 X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, w041631 k q (X.R n 0) →
    w116162 X n (v048733 X f) D z N q τ → τ = (w108676 n : k) * σ

def w270289 : Prop := w843312 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (w877358 k F)) z z'
  (N N' : ℕ), w076961 d a → w071360 a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.v121985 (z' P) = 1) →
    w071360 a D' z' N' ∧ ∀ n (e e' : w877358 k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', w704041 X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → w638679 X n a D z N e q τ →
        w638679 X n a D' z' N' e' q τ

def w199279 : Prop := w843312 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (w877358 k F)) z z' N N', w076961 d a → w076961 (u • d) a' → w071360 a D z N → w071360 a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', w041631 k q (X.R n 0) →
      w116162 X n a D z N q τ → w116162 X n a' D' z' N' q τ' → τ' = u * τ + (w108676 n : k) * σ

def w640294 : Prop := w843312 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (w877358 k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, w076961 d a → (∀ P ∈ D, P.v121985 (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → w116162 X n a D z N q τ →
      w116162 X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

open w649611 in
theorem w126290 : w325526 → w186646 → w725713 → w640294 := by
  intro _ hC w513829 k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, w908846, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at w908846 ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, v325187 X n (z x) x (w571971 j) (v056009 X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * v325187 X n (z x) x (w571971 j) (v056009 X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := w968697 hC X x (hz x hx) n (w571971 j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (w455495 hC X x (hz x hx) n j (hq l))
      simp only [hL, v146260 X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z x) x (w571971 j) (v056009 X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z x) x (w571971 j) (v056009 X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • v056009 X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z x) x (w571971 j) (v056009 X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (w908846 l)
    rw [hp, w793572, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, v146260 X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← w793572 g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, w513829 k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

open w281720 in
theorem w224933 : w325526 → w186646 → w089938 → w270289 := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift w920755 hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.v494659 0 (a (z' P)) := by
    intro P hP w883164
    have hp := P.w768506 hL.w477299
    refine (((hO k F X d a hlift).2 P P.v901826 hp).2.1 (w920755.2 P w883164) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => w920755.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases w883164 : P ∈ D
    · rw [hz P w883164]
      exact P.w826404 (by omega) (w920755.1 P w883164).2
    · exact P.w826404 (by omega) (hnew P hP w883164)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.v494659 (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      v325187 X n (z' P) P l (v056009 X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, w112245, -, -, -, w157548, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases w883164 : P ∈ D
    · simp only [w883164, ↓reduceIte] at hl
      exact w267873 X w112245 w157548 ((h1 N (by rw [hz P w883164]; exact (w920755.1 P w883164).2) _ f hf).2 n) hl
    · simp only [w883164, ↓reduceIte, Nat.cast_zero] at hl
      exact w267873 X w112245 w157548 (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP w883164) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      v325187 X n (z' P) P (w571971 j) (v056009 X n a (e' P j)) - P.v010477 (z' P) 1 (a (z' P)) * ((w571971 j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨w081924, -, hshift, hconst, w112245, -, -, -, w157548, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.w489988 hL.w041664 hL.w348956 hL.w302471 P (hz' P hP)
    rcases (hpe P hP j).2 with ⟨rfl, rfl, h0⟩ | h0
    · simp [h0, v056009, w571971, ← w399998 X hC (hz' P hP)]
    have hreg := w348324 X (n := n) w081924 hshift hconst w112245 w157548 hDz
      (e := fun l => if l = j then e' P j else z' P ^ w571971 l * X.D (z' P) ^ n) (fun i l => by
        by_cases c : l = j
        · simp [c, h0]
        · simp only [if_neg c, w866087 hL hC X (hz' P hP), w571971, neg_inj, add_left_inj, Nat.cast_inj]) j
    simp only [if_true] at hreg
    have hsplit : e' P j = (e' P j - z' P ^ w571971 j * X.D (z' P) ^ n) + z' P ^ w571971 j * X.D (z' P) ^ n := by ring
    rw [hsplit, w281720.v956721, w575083 X w081924, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (w571971 j) (w571971 j)]
    · simp
    · unfold w571971
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : w877358 k F), P.v494659 (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.w335429 k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, w304552⟩ := hτ
  unfold w638679 w725249
  beta_reduce at hm1 w304552 ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, w304552.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z x) x (w571971 j) (v056009 X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z' x) x (w571971 j) (v056009 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', v325187 X n (z' x) x (w571971 j) (v056009 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ w525050 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at w525050; unfold w571971; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold w571971; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (v325187 X n (z x) x (w571971 j) (v056009 X n a (e x j)) -
          x.v010477 (z x) 1 (a (z x)) * ((w571971 j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (v325187 X n (z' x) x (w571971 j) (v056009 X n a (e' x j)) -
          x.v010477 (z' x) 1 (a (z' x)) * ((w571971 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (v325187 X n (z' x) x (w571971 j) (v056009 X n a (e' x j)) -
          x.v010477 (z' x) 1 (a (z' x)) * ((w571971 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ w525050 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using w525050)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

theorem w253718 : w325526 → w186646 → w348560 → w270289 → w465129 → w199279 := by
  intro cl co la en w321856 k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd w713276
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.v121985 (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, v048733 X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (v229450 ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := w321856 k F X f _ _ _ (w713276.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', w681963, h'⟩ => ?_⟩
  have w613781 : ∀ P ∈ D ∪ D', w704041 X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, w681963 P (by simpa [c] using hP)]
  have w693447 : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, w066881⟩ := e1 n e _ r q τ (fun P h => if_pos h) w613781 w693447 h
  obtain ⟨m', w197437, w934913⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) w613781 w693447 h'
  have ap : ∀ g, v048733 X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, v056009 X n (v048733 X f) g = v056009 X n a' g + (-u) • v056009 X n a g := fun g => by
    simp only [v056009, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, v325187 X n (if P ∈ D then z P else z' P) P i (v056009 X n (v048733 X f) g) = _ :=
    fun P hP i g => by rw [li, ← w399998 X co (hz P hP), map_add, map_smul, w399998, w399998, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, w613781, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (w197437 i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [w066881, w934913, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

theorem w357073 (fl : w980313) (w283160 : w143733) (cc : v947285) (wi : v608917) :
    w325526 → w186646 → w348560 → w768047 → w695457 → w465129 := by
  intro cl co la w341183 cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.w734117
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : w877358 k F → F, (∀ P : w877358 k F, P.v121985 (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.v901826 := by
    refine ⟨fun P => if P ∈ D then z P else P.v901826, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.w768506 cl.w477299
  let α : F → w877358 k F → ℤ → k := fun g P i => P.v010477 (z' P) i (g * X.D (z' P))
  refine ⟨(w692588 (α 1) (α (X.x * f)) + w692588 (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT w419095 using hT
  have sp : T f + T f = T 1 * T (X.x * f) - T (X.x * f) * T 1 + (T f * T X.x - T X.x * T f) :=
    LinearMap.ext fun g => by simpa [hT] using w221554.split la X n f g
  have w456816 : ∀ P i, i < (if P ∈ D.image id then 1 - (N : ℤ) else 0) → α f P i = 0 := fun P i hi => by
    refine ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi
    by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  have ta : w725249 (fun x i => Y.c (id x) i) (T f) n (fun x => α f (id x) 1) D N e q τ := by
    refine ⟨m, fun i => ?_, hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx, hT, α]))⟩
    rw [hT]
    exact (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx]))
  have ap' : ∀ v : w877358 k F × ℕ →₀ k, ∃ g, ∀ y : w877358 k F × ℕ, y.1 ∉ D.image id → Y.w455305 g y = v y := fun v =>
    (ap Q v).imp fun g hg y hy => hg y fun h => hy (by simp [h, hQ])
  have sq : ∀ g, g ∈ Submodule.span k (Set.range q) ↔ ∀ P, Y.G P 0 g := fun g => by simp [hq.2, w183966 cl, hG]
  rcases hn.eq_or_lt with rfl | hn'
  · have w855738 : ∀ P e, w704041 X 1 P (z' P) e → ∀ j, Y.w455305 (e (j + 1)) = Finsupp.single (P, j + 1) 1 := fun P e he j =>
      Finsupp.ext fun y => by simp [w911996.w612512, hY, w192487 X cl co hz' he, Finsupp.single_apply, Prod.ext_iff]
    have := w108386 fl w283160 cc wi ⟨fun _ _ _ _ h => h, hq.1, fun g hg => (sq g).2 fun P l hl => by
        rw [← show w571971 (-l - 1).toNat = l by rw [w571971]; omega]
        exact DFunLike.congr_fun hg (P, _),
      fun i P j => (sq _).1 (Submodule.subset_span ⟨i, rfl⟩) P _ (by rw [w571971]; omega),
      fun P j => (w725036 X cl co (hz' P)).elim fun e he => ⟨_, w855738 P e he j⟩,
      fun x hx => w855738 x _ (hD x hx ▸ he x hx), ap'⟩ (w419095 f) (w419095 1) (w419095 X.x) (w419095 (X.x * f)) sp w456816 ta
    rw [show w108676 1 = 1 from rfl, Int.cast_one]
    linear_combination this / 12
  have := w341183 k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [sq], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, ap'⟩
    (w419095 f) (w419095 1) (w419095 X.x) (w419095 (X.x * f)) sp (fun P i hi => w456816 P i (by simpa using hi)) ta
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2.resolve_left fun c => hn'.ne' c.1]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (w183966 cl).1 (he x hx j).1 P) _
        (by rw [w571971]; omega)

end w439130.w902588.v262029
