import P.M46449
import P.M92253
import P.M46480
import P.M69156

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.w830886
open Matrix w581521.LT w581521.LT.A w581521.L Complex Submodule w581521.w933418.w959494
open w933418 (v921748 w940399 Eqv v261831 w014786 w524132)

section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] (β : Module.Basis I ℂ V) {f : V →ₗ[ℂ] V} {χ : I → ℂ} {y : V} {j : I}
theorem co (h : ∀ k, f (β k) = χ k • β k) (y : V) (k : I) : β.repr (f y) k = χ k * β.repr y k := by
  classical
  exact LinearMap.congr_fun (β.ext (f₁ := β.coord k ∘ₗ f) (f₂ := χ k • β.coord k) fun i => by
    by_cases d : i = k <;> simp [h, d]) y
theorem w210605 (h : ∀ k, f (β k) = χ k • β k) {l : ℂ} (e : f y = l • y) (d : β.repr y j ≠ 0) : χ j = l :=
  mul_right_cancel₀ d (by rw [← co β h, e]; simp)
theorem v918387 {N : Submodule ℂ V} (h : ∀ k, k ≠ j → ∃ (f : V →ₗ[ℂ] V) (χ : I → ℂ), (∀ k, f (β k) = χ k • β k) ∧ χ j ≠ χ k ∧ ∀ y ∈ N, f y ∈ N)
    (m : y ∈ N) (d : β.repr y j ≠ 0) : β j ∈ N := by
  classical
  obtain ⟨y, m, d, e⟩ : ∃ y ∈ N, β.repr y j ≠ 0 ∧ ∀ k ∈ Finset.univ.erase j, k ≠ j → β.repr y k = 0 := by
    induction Finset.univ.erase j using Finset.induction with
    | empty => exact ⟨y, m, d, nofun⟩
    | insert i s _ ih =>
      obtain ⟨y, m, d, e⟩ := ih
      obtain rfl | z := eq_or_ne i j
      · exact ⟨y, m, d, (Finset.forall_mem_insert _ _ _).2 ⟨fun a => (a rfl).elim, e⟩⟩
      obtain ⟨f, χ, a, b, c⟩ := h i z
      have t : ∀ k, β.repr (f y - χ i • y) k = (χ k - χ i) * β.repr y k := fun k => by simp [co β a, sub_mul]
      exact ⟨_, sub_mem (c y m) (smul_mem _ (χ i) m), t j ▸ mul_ne_zero (sub_ne_zero.2 b) d, (Finset.forall_mem_insert _ _ _).2
        ⟨fun _ => by rw [t, sub_self, zero_mul], fun k u w => by rw [t, e k u w, mul_zero]⟩⟩
  rw [← β.sum_repr y, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ z => by
    rw [e k (by simp [z]) z, zero_smul]] at m
  exact (smul_mem_iff _ d).1 m
end
variable {D : w063846} {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} {x : w295602 D.n ℂ}
section
variable (h : D.w668408 𝔱 c) (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0)
include a
theorem w261691 {y} (u : x ∈ v015092 𝔱) (w : y ∈ v015092 𝔱) : B D.L x y = 0 := w267521 (V := ⊥) (fun u d w e => by
  rw [← w721392, (a u).1 d w e]; exact funext fun _ => Rat.cast_zero) u w
theorem w871585 (k : ∀ t ∈ 𝔱, B D.L (A.v083616 t) x = 0) : x ∈ v015092 𝔱 := w101330.2 fun φ => (a _).2 fun t u => by
  rw [w605519, ← w881880, ← w953561, show ad D.L ℂ (w512442 _ t) *ᵥ x = 0 from k t u, neg_eq_zero]; exact funext fun _ => φ.map_zero
include h
open LieAlgebra in
theorem w821038 : ∃ (I : Type) (_ : Fintype I) (β : Module.Basis I ℂ (w295602 D.n ℂ)) (χ : v015092 𝔱 → I → ℂ), (∀ t k, B D.L t.1 (β k) = χ t k • β k) ∧
    ∀ j, β j ∈ v015092 𝔱 ∨ ∀ k, k ≠ j → ∃ t, χ t j ≠ χ t k := by
  classical
  letI := w797567 D.L ℂ
  letI := la D.L ℂ
  have := w881889 D.L ℂ D.mem
  let H : LieSubalgebra ℂ (w295602 D.n ℂ) := { v015092 𝔱 with lie_mem' := fun u w => (congrArg (· ∈ v015092 𝔱) (w261691 a u w)).mpr (zero_mem _) }
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (w261691 a x.2 y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => w871585 a fun t u =>
    (w313531 (l := 0) (t := w729349 t) (connectedComponentIn_subset _ _ h.1) (w369817 ((w442634 _ _).trans ((w261691 a (w021289.2 h.2.2)
      (w783293.2 u)).trans (funext fun _ => rfl))))).2 (w261691 a (w783293.2 u) ((H.mem_normalizer_iff' y).1 m _ (w783293.2 u))))
    H.le_normalizer⟩
  have : IsAddTorsionFree (w295602 D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι H) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, β, w, hw⟩ := w117333 b
  refine ⟨I, inferInstance, β, fun t k => ∑ i, w k i * b.baseSupp i t, hw.w648953, fun j => (em (w j = 0)).imp (hw.tor j) fun z k d => ?_⟩
  obtain ⟨i, e⟩ := Function.ne_iff.1 fun e => d (hw.inj j k e z).symm
  obtain ⟨t, u⟩ := w009577 b (Pi.single i 1)
  exact ⟨t, by simpa [u, Pi.single_apply] using e⟩
end
theorem w072722 : w909851 := fun D c 𝔱 ⟨h, a, _⟩ => by
  obtain ⟨I, _, β, χ, e, s⟩ := w821038 h a
  have m : D.v804134 c ≤ 𝔱 := sInf_le h.2
  have y := w021289.2 h.2.2
  refine ⟨⟨h.1, span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (a u).1 (m d) w (m f))⟩, ?_, ?_⟩
  · suffices k : ∀ U U', w014786 c 𝔱 U → w014786 c 𝔱 U' → {j | β j ∈ v015092 U} = {j | β j ∈ v015092 U'} → U ≤ U' from
      Set.Finite.of_finite_image (f := fun U => {j | β j ∈ v015092 U}) (Set.toFinite _) fun U u U' u' q =>
        (k U U' u u' q).antisymm (k U' U u' u q.symm)
    refine fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => ?_
    rw [← neg_mem_iff, ← w769347 h.1 b.2, ← w021289, w442634]
    refine mem_comap.1 (v049065 β fun j d => mem_comap.2 ((s j).elim (fun z => w261691 a y z ▸ zero_mem _) fun z => ?_))
    exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (v918387 β (fun k f => (z k f).elim fun t g => ⟨_, _, e t, g, fun _ => w267521
      (fun r r' w w' => w721392 (L := D.L) r w ▸ w783293.2 (u.2.1 r r' w w')) t.2⟩) (w021289.2 (w922871 u.1.1.2.2 w b.1)) d))
  obtain ⟨f, f1, f2, w207706⟩ := exists_fun_fin_finrank_span_eq ℂ {z : w295602 D.n ℂ | (∀ j, IsAlgebraic ℚ (z j)) ∧
    (∀ h ∈ v015092 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : w427199 D.n ℂ, w954675 D.L g → (∀ h ∈ v015092 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : w295602 D.n ℂ | _} = G at f f1 f2 w207706
  have t : ⊤ ≤ span ℂ G := fun y _ => v049065 β fun j _ => (s j).elim (fun z => w121806.2 (fun u d => subset_span (hG.le
    ⟨fun _ => isAlgebraic_rat ℚ _, fun t b => ⟨0, (w261691 a b (w783293.2 d)).trans (zero_smul _ _).symm⟩,
      fun g _ b => ⟨1, (b _ (w783293.2 d)).trans (one_smul _ _).symm⟩⟩)) z) fun z => by
    have l : ∀ y, (∀ t : v015092 𝔱, B D.L t.1 y = χ t j • y) → ∃ r : ℂ, r • β j = y := fun y b => mem_span_singleton.1
      (v049065 β fun k d => by_contra fun q => (z k fun o => q (o ▸ mem_span_singleton_self _)).elim fun t g =>
        g (w210605 β (e t) (b t) d).symm)
    obtain ⟨y, w253539, w223984, y2⟩ := w333840 (E := algebraicClosure ℚ ℂ) (β.ne_zero j)
    obtain ⟨r, rfl⟩ := l y fun t => by
      have := w121806 (V := LinearMap.eqLocus ((B D.L).flip y) ((β.coord j ∘ₗ (B D.L).flip (β j)).smulRight y)).2 (fun u d => by
        have o := e ⟨_, w783293.2 d⟩ j
        have := y2 (ad D.L ℂ (A.v083616 u) - χ ⟨_, w783293.2 d⟩ j • 1) (fun i k => sub_mem (w825297 (fun _ => SubfieldClass.ratCast_mem _ _) i k)
          (mul_mem (mem_algebraicClosure_iff.2 ⟨_, (charpoly_monic _).ne_zero, (ev u).2 ⟨_, β.ne_zero j, o⟩⟩) (by
            by_cases q : i = k <;> simp [one_apply, q]))) (by rw [sub_mulVec, smul_mulVec, one_mulVec]; exact sub_eq_zero.2 o)
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, ← w532108] at this
        simpa [show B D.L (A.v083616 u) (β j) = _ from o] using this) t.2
      simpa [e] using this
    refine (smul_mem_iff _ (left_ne_zero_of_smul w253539)).1 (subset_span (hG.le ⟨fun k => mem_algebraicClosure_iff.1 (w223984 k), fun t b =>
      ⟨_, by rw [mulVec_smul, ← w532108, e ⟨t, b⟩, smul_comm]⟩, fun g g1 g2 => (l (g *ᵥ β j) fun t => ?_).imp fun q o => by
        rw [mulVec_smul, ← o, smul_comm]⟩))
    rw [← mulVec_smul, ← e, w532108, w532108, g1.w059037, g2 _ t.2]
  subst hG
  refine ⟨(Module.Basis.mk w207706 (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]

variable {α β : w427199 D.n ℚ} {d d' p m : ℕ}
theorem w912447 {n : ℕ} {A : w427199 n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : w427199 n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem v817523 (h : ∀ i j, (d * α i j).den = 1) (h' : ∀ i j, (d' * β i j).den = 1) : ∀ i j, ((d * d' : ℕ) * (α * β) i j).den = 1 :=
  let ⟨a, e⟩ := w912447.1 h; let ⟨b, e'⟩ := w912447.1 h'
  w912447.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem w110854 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨w954675.mul h.1 h'.1, fun y a => by
  change w343542 (α * β) *ᵥ y ∈ _
  rw [w932100, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem w138600 (h : w940399 D D d α) (h' : w940399 D D d' β) : w940399 D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', w110854 b b', γ' * γ, w110854 e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨v817523 (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ v817523 (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem w043492 (h : Eqv p m α 1) (h' : Eqv p m β 1) : Eqv p m (α * β) 1 := by
  obtain ⟨⟨k, A, e⟩, k', A', e'⟩ := And.intro h h'
  refine ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A'), ?_⟩
  have : w933418.w277309 ((p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A')) =
      (p : ℚ) ^ k' • w933418.w277309 A + (p : ℚ) ^ k • w933418.w277309 A' + (m : ℚ) • (w933418.w277309 A * w933418.w277309 A') := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_apply]; push_cast; rfl
  rw [this, smul_add, smul_add, smul_smul (m : ℚ) m, ← smul_mul_smul_comm, smul_comm (m : ℚ), smul_comm (m : ℚ), ← e, ← e',
    smul_mul_smul_comm, smul_smul, smul_smul, mul_comm (_ ^ k'), ← pow_add, ← smul_add, ← smul_add]
  congr 1; noncomm_ring
theorem small (a2 : w810138.F.w410957) (v : v921748 p) (pp : p.Prime) {k : ℕ} {A : w427199 D.n ℤ} (e : w933418.w277309 A = (p : ℚ) ^ k • α)
    (h : ∀ b, w925767.w820043 (w933418.v083616 α) b → b ∈ v.V ∧ ‖b‖ < 1) {b} (o : w925767.w820043 (w933418.v083616 α) b) : b = 0 := by_contra fun z => by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ≠ 0 ∧ w925767.w820043 (w933418.v083616 α) a :=
    ⟨((minpoly ℚ α).rootSet_finite ℂ).toFinset.erase 0, fun _ => by simp [w925767.w889202]⟩
  have w : ∀ σ : LT.A.w509195, ∀ a ∈ T, σ a ∈ T := fun σ a m => let ⟨a0, y, w253539, u⟩ := (hT a).1 m
    (hT _).2 ⟨(map_ne_zero σ).2 a0, S σ y, w699584 w253539, (Top.U.v458770 σ y).symm.trans ((congrArg (S σ) u).trans (w768669 _ _ _))⟩
  obtain ⟨q, hq⟩ := w223935 a2 (c := ∏ a ∈ T, a) fun σ => (map_prod σ _ _).trans (Finset.prod_equiv σ.toEquiv
    (fun a => ⟨w σ a, fun m => σ.symm_apply_apply a ▸ w σ.symm _ m⟩) fun _ _ => rfl)
  have d := w925767.w011351 (q := p) (hq ▸ prod_mem fun a m => let ⟨_, y, w253539, u⟩ := (hT a).1 m
    ⟨k, w925767.w182879 (A := A) ⟨y, w253539, by
      rw [mul_smul, ← u, ← smul_mulVec]
      exact congrArg (· *ᵥ y) (Matrix.ext fun i j => by simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))⟩⟩)
    (pp.coprime_iff_not_dvd.2 fun ⟨s, u⟩ => pp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced (Int.natCast_dvd.1
      (w925767.v511997 v.V pp v.lt (by
        rw [show (q.num : ℂ) = p * (s * q) by rw [← mul_assoc, ← Nat.cast_mul, ← u]; exact_mod_cast q.den_mul_eq_num.symm, map_mul]
        exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 (mul_mem (natCast_mem _ s)
          (hq ▸ prod_mem fun a m => (h a ((hT a).1 m).2).1)))).trans_lt v.lt))) ⟨s, u⟩)).symm
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hq
  have := Finset.prod_induction_nonempty (fun a => a) (‖·‖ < 1) (fun a a' u u' => (norm_mul a a').trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) u u'.le)) ⟨b, (hT b).2 ⟨z, o⟩⟩ fun a m => (h a ((hT a).1 m).2).2
  rw [← hq, norm_intCast] at this
  exact Finset.prod_ne_zero_iff.2 (fun a m => ((hT a).1 m).1)
    (hq.symm.trans (Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))))
theorem v791575 (h : c ∈ D.X) (g : w954675 D.L α) (i : α * β = 1) {l s : ℂ} (x0 : x ≠ 0) (e : w933418.v083616 α *ᵥ x = l • x)
    (f : B D.L (v337716 c) x = s • x) : ‖l‖ = 1 := by_contra fun z => by
  have k : ∀ (y : w295602 D.n ℂ) (l' : ℂ), w933418.v083616 α *ᵥ y = l' • y → ‖l'‖ = ‖l‖ → x ⬝ᵥ w825663 D.L ℂ *ᵥ y = 0 := fun y l' e' q => by_contra fun d => by
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ y) (w954675.w825663 (g := w933418.v083616 α) (g' := w933418.v083616 β) (Top.U.w949582.v508012 ℂ g)
      ((Top.U.w675402 _ _).symm.trans (i ▸ Top.U.w568596)))
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec x, vecMul_transpose, e, e', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    have := congrArg norm this
    rw [norm_mul, q, norm_one] at this
    exact z (by nlinarith [norm_nonneg l])
  have a : x ∈ span ℂ {x, S A.w391106 x} ∧ S A.w391106 x ∈ span ℂ {x, S A.w391106 x} := ⟨subset_span (.inl rfl), subset_span (.inr rfl)⟩
  refine x0 (v253188 (L := D.L) (J := c) (W := span ℂ {x, S A.w391106 x}) (connectedComponentIn_subset _ _ h) (fun w b => ?_) (fun w b => ?_)
    x a.1 fun w b => ?_) <;> obtain ⟨r, r', rfl⟩ := mem_span_pair.1 b
  · rw [map_add, w768669, w768669, w566658]
    exact add_mem (smul_mem _ _ a.2) (smul_mem _ _ a.1)
  · rw [map_add, map_smul, map_smul, f, ← w434389, ← w474321, f, w768669]
    exact add_mem (smul_mem _ _ (smul_mem _ _ a.1)) (smul_mem _ _ (smul_mem _ _ a.2))
  · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, k x l e rfl, k (S A.w391106 x) _
      ((Top.U.v458770 A.w391106 x).symm.trans ((congrArg (S A.w391106) e).trans (w768669 _ _ _))) (norm_star l), smul_zero, smul_zero, add_zero]
theorem w410655 (a2 : w810138.F.w410957) : w873909 := fun D c 𝔱 b => by
  obtain ⟨-, -, e, -, he⟩ := w072722 D c 𝔱 b
  have le : span ℂ (v337716 '' (w398963 𝔱 : Set (w295602 D.n ℝ))) ≤ v015092 𝔱 := span_le.2 (Set.image_subset_iff.2 fun _ => w021289.2)
  refine ⟨⟨smul_mem _ _ (subset_span ⟨c, b.1.2.2, rfl⟩), fun x l x0 q => ?_⟩, fun p v m h h' δ δ' pp w042049 c1 c2 t t' => ?_⟩
  · rw [w758509, smul_mulVec, ← eq_inv_smul_iff₀ I_ne_zero, smul_smul] at q
    obtain ⟨k, -, u⟩ := w648953 (connectedComponentIn_subset _ _ b.1.1) x0 q
    exact ⟨-k, by rw [inv_mul_eq_iff_eq_mul₀ I_ne_zero, ← mul_assoc, I_mul_I] at u; simp [u]⟩
  have k : ∀ {h δ}, w189078 𝔱 h → v261831 v 𝔱 m h δ → ∃ (κ : _ → ℤ) (l : _ → ℂ), (∀ i, ad D.L ℂ h *ᵥ e i = (κ i : ℂ) • e i) ∧
      (∀ i, w933418.v083616 δ *ᵥ e i = l i • e i) ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ κ i := fun {h δ} c1 t => by
    choose s hs using fun i => (he i).1 h (le c1.1)
    choose κ hκ using fun i => c1.2 _ _ (e.ne_zero i) (hs i)
    choose l hl using fun i => (he i).2 (w933418.v083616 δ) (Top.U.w949582.v508012 ℂ t.1.choose_spec.2.1.1) fun w u =>
      w121806 (V := LinearMap.eqLocus (w933418.v083616 δ).mulVecLin .id).2 (fun a o => (Top.U.w172034 δ a).trans (congrArg _ (t.2.1 a o))) u
    exact ⟨κ, l, fun i => hκ i ▸ hs i, hl, fun i => t.2.2.2 _ _ _ (e.ne_zero i) (hκ i ▸ hs i) (hl i)⟩
  obtain ⟨⟨κ, l, w456038, w475049, w303567⟩, κ', l', k1', w119288, w771312⟩ := And.intro (k c1 t) (k c2 t')
  have p0 : v.V.valuation p ≠ 0 := (map_ne_zero _).2 (Nat.cast_ne_zero.2 pp.ne_zero)
  have ex : ∀ x : w295602 D.n ℂ, x ≠ 0 → ∃ i, e.repr x i ≠ 0 := fun x x0 => Finsupp.ne_iff.1 (e.repr.map_ne_zero_iff.2 x0)
  obtain ⟨⟨⟨j, t1⟩, t2, w823203, -⟩, ⟨j', w368369⟩, w740169, w673979, -⟩ := And.intro t t'
  refine ⟨⟨⟨j + j', pow_add p j j' ▸ w138600 t1 w368369⟩, fun a o => by rw [← mulVec_mulVec, w740169 a o, t2 a o], w043492 w823203 w673979,
    fun x r s x0 q q' => ?_⟩, ?_⟩
  · obtain ⟨i, d⟩ := ex x x0
    have a1 := w210605 e (f := (ad D.L ℂ (h + h')).mulVecLin) (χ := fun i => (κ i + κ' i : ℤ)) (fun i => by
      rw [mulVecLin_apply, w512220, add_mulVec, w456038, k1', Int.cast_add, add_smul]) q d
    have a2 := w210605 e (f := (w933418.v083616 (δ * δ')).mulVecLin) (χ := fun i => l' i * l i) (fun i => by
      rw [mulVecLin_apply, show w933418.v083616 (δ * δ') = w933418.v083616 δ * w933418.v083616 δ' from Top.U.w675402 _ _, ← mulVec_mulVec, w119288, mulVec_smul, w475049,
        smul_smul]) q' d
    rw [← a2, ← Int.cast_injective a1, map_mul, w303567, w771312, zpow_add₀ p0, mul_comm]
  rintro ⟨m, rfl⟩ rfl
  obtain rfl : κ = κ' := funext fun i => Int.cast_injective (smul_left_injective ℂ (e.ne_zero i) ((w456038 i).symm.trans (k1' i)))
  choose s hs using fun i => (he i).1 _ (w021289.2 b.1.2.2)
  obtain ⟨⟨-, g, β, -, w674330, w399631, w514551⟩, -, g', β', -, -, w854862, -⟩ := And.intro t1 w368369
  have u := fun i => v791575 b.1.1 g.1 w399631 (e.ne_zero i) (w475049 i) (hs i)
  have u' := fun i => v791575 b.1.1 g'.1 w854862 (e.ne_zero i) (w119288 i) (hs i)
  have w702372 : ∀ i, l i ≠ 0 := fun i => norm_ne_zero_iff.1 ((u i).trans_ne one_ne_zero)
  have q : ∀ i, w933418.v083616 ((3 : ℚ)⁻¹ • (β * (δ' - δ))) *ᵥ e i = ((3 : ℂ)⁻¹ * (l' i / l i - 1)) • e i := fun i => by
    have := congrArg (Top.U.w246276 ℂ β *ᵥ ·) (show Top.U.w246276 ℂ δ *ᵥ _ = _ from w475049 i)
    simp only [mulVec_mulVec, ← Top.U.w675402, w674330, Top.U.w568596, one_mulVec, mulVec_smul] at this
    rw [show w933418.v083616 ((3 : ℚ)⁻¹ • (β * (δ' - δ))) = (3 : ℂ)⁻¹ • (Top.U.w246276 ℂ β * (w933418.v083616 δ' - w933418.v083616 δ)) from Matrix.ext fun i j => by
      simp [mul_apply, Top.U.w246276], smul_mulVec, ← mulVec_mulVec, sub_mulVec, w475049, w119288, ← sub_smul, mulVec_smul,
      (eq_inv_smul_iff₀ (w702372 i)).2 this.symm, smul_smul, smul_smul, mul_assoc, ← div_eq_mul_inv, sub_div, div_self (w702372 i)]
  obtain ⟨⟨r, A, eA⟩, ⟨r', A', w062442⟩, C, w164545⟩ := And.intro w823203 (And.intro w673979 (w912447.1 fun i j => (w514551 j i).2))
  have z := fun i => small a2 v pp (k := j + (r + r')) (A := C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) (by
    have : w933418.w277309 (C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) = C.map (Int.castRingHom ℚ) *
        ((3 : ℚ)⁻¹ • ((p : ℚ) ^ r • ((3 * m : ℕ) : ℚ) • w933418.w277309 A' - (p : ℚ) ^ r' • ((3 * m : ℕ) : ℚ) • w933418.w277309 A)) := by
      refine (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg _ (Matrix.ext fun i j => ?_))
      simp only [map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, eq_intCast]; push_cast; ring
    rw [this, w164545, ← eA, ← w062442, smul_smul, smul_smul, mul_comm (_ ^ r'), ← smul_sub, sub_sub_sub_cancel_right, smul_smul,
      smul_mul_smul_comm, smul_smul]
    congr 1; push_cast; ring) (fun a ⟨x, x0, o⟩ => by
      obtain ⟨i, d⟩ := ex x x0
      rw [← w210605 e (f := mulVecLin _) q o d]
      refine ⟨mul_mem ((v.V.valuation_le_one_iff _).1 ?_) (sub_mem ((v.V.valuation_le_one_iff _).1 ?_) (one_mem _)), ?_⟩
      · rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (not_lt.1 fun w => w042049 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1
          (Int.natCast_dvd_natCast.1 (w925767.v511997 v.V pp v.lt (by exact_mod_cast w)))))
      · rw [map_div₀, w303567, w771312, div_self (zpow_ne_zero _ p0)]
      · have := norm_sub_le (l' i / l i) 1
        rw [norm_div, u, u', norm_one] at this
        rw [norm_mul, norm_inv, Complex.norm_ofNat]; linarith) ⟨_, e.ne_zero i, q i⟩
  have : (w933418.v083616 δ).mulVecLin = (w933418.v083616 δ').mulVecLin := e.ext fun i => by
    rw [mulVecLin_apply, mulVecLin_apply, w475049, w119288, (div_eq_one_iff_eq (a := l' i) (w702372 i)).1 (by simpa [sub_eq_zero] using z i)]
  exact map_injective Rat.cast_injective (ext_iff_mulVec.2 (LinearMap.congr_fun this))
end w581521.w243304.w830886
