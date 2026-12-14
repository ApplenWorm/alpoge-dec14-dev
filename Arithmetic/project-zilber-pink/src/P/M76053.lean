import P.M86749
import P.M95031
import P.M91548
import P.M76348
import P.M64255
import P.M53171
import P.M37336
import P.M54998
import P.M19542

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.R
open Matrix Module w581521.L w581521.w234091 w581521.E
variable {D D' D'' : w063846} {U V : w508236 D.n} {U' : w508236 D'.n} {x y : w295602 D.n ℝ} {y' : w295602 D'.n ℝ} {y'' : w295602 D''.n ℝ} {α : w271790 D D'} {β : w271790 D' D''}

def w379601 (D D' : w063846) (U : w508236 D.n) (α : w271790 D D') (y : w295602 D.n ℝ) (y' : w295602 D'.n ℝ) : Prop :=
  y' ∈ D'.X ∧ ∀ x ∈ U, (∀ x' ∈ U, α *ᵥ (ad D.L ℚ x *ᵥ x') = ad D'.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x')) ∧
  ad D'.L ℝ y' *ᵥ w729349 (α *ᵥ x) = w343542 α *ᵥ (ad D.L ℝ y *ᵥ w729349 x)
theorem w660168 {P : w295602 D'.n ℚ → Prop} (h : ∀ a ∈ U, P (α.mulVecLin a)) : ∀ x ∈ U.map α.mulVecLin, P x := fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem w379601.mono (h : w379601 D D' U α y y') (l : V ≤ U) : w379601 D D' V α y y' :=
  ⟨h.1, fun a u => ⟨fun b v => (h.2 a (l u)).1 b (l v), (h.2 a (l u)).2⟩⟩
theorem w379601.v029958 (h : w379601 D D' U α y y') : ∀ w ∈ w398963 U, ad D'.L ℝ y' *ᵥ w343542 α *ᵥ w = w343542 α *ᵥ ad D.L ℝ y *ᵥ w := by
  simp only [mulVec_mulVec]
  exact w763171.w904596 fun a u => by rw [← mulVec_mulVec, ← mulVec_mulVec, w506176, (h.2 a u).2]
theorem w379601.comp (h : w379601 D D' U α y y') (h' : w379601 D' D'' U' β y' y'') (l : ∀ a ∈ U, α *ᵥ a ∈ U') : w379601 D D'' U (β * α) y y'' :=
  ⟨h'.1, fun a u => by
    simp only [w932100, ← mulVec_mulVec]
    exact ⟨fun b v => by rw [(h.2 a u).1 b v, (h'.2 _ (l a u)).1 _ (l b v)], by rw [(h'.2 _ (l a u)).2, (h.2 a u).2]⟩⟩
theorem w379601.symm (h : w379601 D D' U α y y') (o : D.w496948 U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) :
    ∃ β : w271790 D' D, (∀ a ∈ U, β *ᵥ α *ᵥ a = a) ∧ w379601 D' D (U.map α.mulVecLin) β y' y := by
  obtain ⟨f, e⟩ := (α.mulVecLin.comp U.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u =>
    Subtype.ext (i a a.2 u))
  have k : ∀ a ∈ U, LinearMap.toMatrix' (U.subtype.comp f) *ᵥ α *ᵥ a = a := fun a u =>
    (LinearMap.toMatrix'_mulVec _ _).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))
  refine ⟨_, k, o.1, w660168 fun a u => ⟨w660168 fun b v => ?_, ?_⟩⟩
  · rw [mulVecLin_apply, mulVecLin_apply, ← (h.2 a u).1 b v, k a u, k b v, k _ (o.2.1 a u b v)]
  · rw [mulVecLin_apply, k a u, (h.2 a u).2, mulVec_mulVec (_ *ᵥ _), w763171.w904596 (B := 1) (fun b v => by
      rw [← mulVec_mulVec, w506176, w506176, k b v, one_mulVec]) _ (o.2.2 a u), one_mulVec]
theorem w379601.w983705 (h : w379601 D D' U α y y') (t : D.v970510 U y) : D'.v970510 (U.map α.mulVecLin) y' := by
  refine ⟨⟨h.1, w660168 fun a u => w660168 fun b v => ⟨_, t.1.2.1 a u b v, (h.2 a u).1 b v⟩,
    w660168 fun a u => (w211200 α).ge ⟨_, t.1.2.2 a u, (h.2 a u).2.symm⟩⟩, fun W s l =>
    Submodule.map_le_iff_le_comap.2 ((t.2 (U ⊓ W.comap α.mulVecLin) (fun a u b v => ⟨t.1.2.1 a u.1 b v.1,
      show α *ᵥ _ ∈ W from (h.2 a u.1).1 b v.1 ▸ s _ u.2 _ v.2⟩) fun w m => w442435.ge ⟨m.1, w034229.2 (l ⟨(w211200 α).ge
        ⟨w, m.1, rfl⟩, -(w343542 α *ᵥ ad D.L ℝ y *ᵥ w), ?_⟩)⟩).trans inf_le_right)⟩
  rw [map_neg, mulVecLin_apply, h.v029958 _ (v286093.w807714 t.1 m.1), w769347 t.1.1 m.2, mulVec_neg, neg_neg]
theorem w182181 (h : D.Hom D' α) (u : y ∈ D.X) : w379601 D D' U α y (w343542 α *ᵥ y) :=
  have k : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by rw [mulVec_mulVec, h.1, mulVec_mulVec]
  ⟨h.2 y u, fun a _ => ⟨fun b _ => k a b, w544874.w577332 fun φ => by rw [w194913, w717446, w717446, w194913, k]⟩⟩
theorem w412739 (u : x ∈ D.v460018 (D.w481399 U) y) : w379601 D D U 1 y x := ⟨u.1, fun a v => by
  simp only [one_mulVec, w261683, implies_true, true_and]
  rw [← sub_eq_zero, ← sub_mulVec, ← w550753, w605519, w796401.1 u.2 _ (w663332 v), neg_zero]⟩
theorem w712628 (w207706 : w931733) (w924829 : F.w311857) (m0 : v132643) (k : K) (w130284 : w825489) (w159225 : w628073) (pc : w516496) {C : D.v410370} {C' : D'.v410370} {σ u v}
    (r : w287700 D D' U α y y') (m : C.w180751 σ y y u) (m' : C'.w180751 σ y' y' v) : w693517 u v U α α := by
  obtain ⟨E, e, P, h, i, co⟩ := pc D D' C C'
  obtain ⟨G, g⟩ := (w159225 D D' E e h).1 U α
  have mp := (i σ _ _ fun N => w283160 e (u N) (v N)).2 ⟨y, y, u, y', y', v, m, m', rfl, rfl, fun _ _ => w608540⟩
  have c := w566471.w299835 w207706 w924829 m0 k w130284 co mp ((((w159225 D D' E e h).2.2 U α G g).2.2 y y').2 r)
  rw [w304861 (P.wf _ _ _ _ mp).2.2.2.1, v747052.w462775] at c
  refine (w665648 (C.wf _ _ _ _ m).2.2.2.1 (C'.wf _ _ _ _ m').2.2.2.1).2 fun z a => And.right ((v747052.w777832 g).1 ?_)
  rw [← v747052.w560952]
  exact c _ ((v747052.w777832 g).2 ⟨a, rfl⟩)

variable (D U y) in
def w413510 : Prop := ∃ (g : ℕ) (ρ : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ) (τ : w810138.w300491 g), τ ∈ w810138.w499241 g ∧ Set.InjOn ρ U ∧
  (∀ x ∈ U, w810138.w238469 (ρ x) ∧ ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : w295602 D.n ℝ →ₗ[ℝ] w810138.v460876 g ℝ,
    (∀ x, r (w729349 x) = w810138.toR (ρ x)) ∧ ∀ x ∈ w398963 U, w810138.w040329 τ * r x - r x * w810138.w040329 τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
theorem w445198 : w767836 D U y ↔ D.v970510 U y ∧ U ≤ D.v804134 y ∧ ∀ V ≤ U, V ≠ ⊥ → D.v970510 V y → ¬ w413510 D V y :=
  and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ => ⟨fun h t ⟨g, ρ, τ, r⟩ => h g ρ τ ⟨t, r⟩,
    fun h g ρ τ r => h r.1 ⟨g, ρ, τ, r.2⟩⟩))
theorem w379601.v331752 (h : w379601 D D' U α y y') (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : ∀ a ∈ U, α *ᵥ a ∈ U') (s : w413510 D' U' y') : w413510 D U y := by
  obtain ⟨g, ρ, τ, s1, s2, w624511, r, w886459, w407511⟩ := s
  exact ⟨g, ρ.comp α.mulVecLin, τ, s1, fun a u b v e => sub_eq_zero.1 (i _ (sub_mem u v) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 (s2 (l a u) (l b v) e)))), fun a u => ⟨(w624511 _ (l a u)).1, fun b v => (congrArg ρ ((h.2 a u).1 b v)).trans
      ((w624511 _ (l a u)).2 _ (l b v))⟩, r.comp (w343542 α).mulVecLin, fun a => (congrArg r (w506176 α a)).trans (w886459 _), fun w u =>
        (w407511 _ (w034229.1 (w156905.2 l u))).trans (congrArg (fun z => (2 : ℝ) • r z) (h.v029958 w u))⟩
theorem w970353 (on : w174642.w242089) {g m : ℕ} {J : w295602 D.n ℝ} (c : w174642.v748001 D.L J g m) (h : y ∈ v202846 D.L J) : w413510 D ⊤ y := by
  obtain ⟨c⟩ := Top.U.w584467 w810138.w550940 on c h
  let φ : w810138.v460876 g ℚ →+* w810138.v460876 g ℝ := (Rat.castHom ℝ).mapMatrix
  refine ⟨g, Fintype.linearCombination ℚ c.ρ, c.τ₀, c.mem, ((injective_iff_map_eq_zero _).2 fun a u =>
    funext (Fintype.linearIndependent_iff.1 c.ind a u)).injOn,
    fun a _ => ⟨?_, fun b _ => w357368 _ c.lie a b⟩, Fintype.linearCombination ℝ fun k => φ (c.ρ k), fun a => ?_, fun w _ => ?_⟩
  · simp only [w810138.w238469, Fintype.linearCombination_apply, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, c.w886904, smul_zero, Finset.sum_const_zero]
  · ext; simp [Fintype.linearCombination_apply, φ, w810138.toR, w729349, Matrix.sum_apply]
  · have := w357368 (L := D.L) (fun k => φ (c.ρ k)) (fun i j => by
      rw [← map_mul, ← map_mul, ← map_sub, c.lie]
      ext; simp [φ, Matrix.sum_apply]) y w
    rw [← (((w810138.w550940 g).1 _ c.mem).2.2.2.2 _).1 c.w040329, Fintype.linearCombination_apply, Fintype.linearCombination_apply, this,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
        (Commute.map ((c.w481399 k).1 i) φ).smul_right _).smul_left _ : Commute (∑ k, c.t k • (c.z k).map Rat.cast) _).eq,
      add_sub_add_right_eq_sub, smul_sub]
    rfl
theorem w379601.w336717 (h : w379601 D D' U α y y') (e : w767836 D U y) (i : ∀ a ∈ U, α *ᵥ a = 0 → a = 0) (l : U.map α.mulVecLin ≤ D'.v804134 y') :
    w767836 D' (U.map α.mulVecLin) y' := by
  obtain ⟨β, w747348, w583709⟩ := h.symm e.1.1 i
  refine w445198.2 ⟨h.w983705 e.1, l, fun V u v t s => ?_⟩
  have k : ∀ w ∈ V, β *ᵥ w ∈ U ∧ α *ᵥ β *ᵥ w = w := fun w m => (u m).elim fun a p => by
    rw [← p.2, mulVecLin_apply, w747348 a p.1]; exact ⟨p.1, rfl⟩
  have l' : V.map β.mulVecLin ≤ U := Submodule.map_le_iff_le_comap.2 fun w m => (k w m).1
  exact (w445198.1 e).2.2 _ l' (fun z => v (eq_bot_iff.2 fun w m => (k w m).2.symm.trans ((congrArg _ (z.le ⟨w, m, rfl⟩)).trans
    (mulVec_zero _)))) ((w583709.mono u).w983705 t) ((h.mono l').v331752 (fun a m => i a (l' m))
      (w660168 fun w m => (k w m).2.symm ▸ m) s)
theorem w731507 (h : D.w668408 V y) : D.v804134 y ≤ V := sInf_le h.2
theorem w946055 (h : D.Hom D' α) (u : y ∈ D.X) : (D.v804134 y).map α.mulVecLin ≤ D'.v804134 (w343542 α *ᵥ y) :=
  have a := w958473 (h.2 y u)
  Submodule.map_le_iff_le_comap.2 (w731507 ⟨u, fun b v c w => show α *ᵥ _ ∈ D'.v804134 _ from
    ((w182181 (U := ⊤) h u).2 b trivial).1 c trivial ▸ a.2.1 _ v _ w, w034229.2 a.2.2⟩)
theorem w215466 {a : w295602 D.n ℚ} : a ∈ w568142 D U V ↔ ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ V := by
  simp only [w568142, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, w605519 a, neg_mem_iff]
theorem w072501 (h : D.w496948 V y) : D.w668408 (w568142 D V V) y :=
  ⟨h.1, fun a u b v => w215466.2 fun c w => by
    rw [← sub_eq_of_eq_add (v511422 a b c)]
    exact sub_mem (w215466.1 u _ (w215466.1 v c w)) (w215466.1 v _ (w215466.1 u c w)),
    w990276.2 fun φ => w215466.2 ((w842896.1 h).2.2 φ)⟩
theorem w850447 (h : D.w496948 V y) : w568142 D V V ≤ V ⊔ D.w481399 V := fun a u => by
  obtain ⟨v, v1, v2⟩ := w582146 V (fun _ => v286093.w458269 h) a
  refine Submodule.mem_sup.2 ⟨v, v1, a - v, w860166.2 fun b w => v286093.w458269 h ?_ fun c m => ?_, add_sub_cancel _ _⟩
  · rw [mulVec_sub, w605519]
    exact sub_mem (neg_mem (w215466.1 u b w)) (h.2.1 b w v v1)
  · rw [w519622, v2 _ (h.2.1 b w c m), neg_zero]
abbrev w988684 (D : w063846) (y : w295602 D.n ℝ) : w508236 D.n → Prop := Minimal fun V => D.v970510 V y ∧ V ≠ ⊥
theorem split (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (t : D.v970510 U y) (l : U ≤ D.v804134 y) (d : U ≠ ⊥) :
    ∃ V V', w988684 D y V ∧ D.v970510 V' y ∧ V' ≤ D.w481399 V ∧ U = V ⊔ V' ∧ V' < U := by
  obtain ⟨V, v, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V => D.v970510 V y ∧ V ≠ ⊥) U ⟨t, d⟩
  have o := m.1.1.1
  have o' := w733777 t.1 (w924829 D V y o).2.2.2.1
  obtain ⟨V', a1, a2, a3⟩ := (w485162 D _ y).1 o'
  have w560602 : U ≤ V ⊔ U ⊓ D.w481399 V := fun a u => by
    obtain ⟨b, w747348, c, c1, rfl⟩ := Submodule.mem_sup.1 (w850447 o (w731507 (w072501 o) (l u)))
    exact Submodule.add_mem_sup w747348 ⟨(U.add_mem_iff_right (v w747348)).1 u, c1⟩
  have w531508 : w398963 (U ⊓ D.w481399 V) ⊓ D.pp y ≤ w398963 V' := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (w156905.2 a1)) (by
    rw [w396689 o', w396689 a2.1]
    exact Nat.mul_le_mul_left 2 ((w497427 D _ y o').2.1 V' a2.1 a3.ge).1)).ge.trans inf_le_left
  refine ⟨V, V', m, a2, a1.trans inf_le_right, le_antisymm (t.2 _ (fun a u b w => ?_) fun w u => ?_) (sup_le v (a1.trans inf_le_left)),
    (a1.trans inf_le_left).lt_of_ne fun e => m.1.2 (eq_bot_iff.2 (((w485162 D V y).2 m.1.1).2.1.ge.trans (Submodule.span_le.2 ?_)))⟩
  · obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
    obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
    rw [w512220, add_mulVec, mulVec_add, mulVec_add, w860166.1 (a1 q').2 a p, w605519 a' b, w860166.1 (a1 p').2 b q, add_zero, neg_zero,
      zero_add]
    exact Submodule.add_mem_sup (o.2.1 a p b q) (a2.1.2.1 a' p' b' q')
  · obtain ⟨b, w747348, c, c1, rfl⟩ := Submodule.mem_sup.1 (w384980.le (w156905.2 w560602 u.1))
    rw [w384980, ← neg_mem_iff, ← w769347 o.1 u.2, mulVec_add, mulVec_add]
    exact Submodule.add_mem_sup (v286093.w807714 o (v286093.w807714 o w747348)) (w531508 ⟨v286093.w807714 o' (v286093.w807714 o' c1), _, rfl⟩)
  · rintro _ ⟨a, p, b, q, rfl⟩
    exact w860166.1 (a1 (e.ge (v q))).2 a p
theorem w099896 (e : w767836 D U y) (t : D.v970510 V y) (l : V ≤ U) : w767836 D V y := ⟨t, l.trans e.2.1, fun W u => e.2.2 W (u.trans l)⟩

end w581521.w209888.R
