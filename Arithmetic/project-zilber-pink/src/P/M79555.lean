import P.M70342
import P.M81385
import P.M48663
import P.M75423

set_option autoImplicit false
noncomputable section
namespace w581521.LT.R
open Matrix w581521.Lie LieAlgebra Finset

theorem w613229 : w677806 := fun 𝔤 _ _ _ _ H r b 𝔥 red ne ⟨μ, m, m0⟩ w085426 => by
  obtain ⟨κ, _, B, w, W⟩ := w117333 b
  obtain ⟨R, rfl, va⟩ := w103184 b B W.w648953 W.tor W.inj (fun i => W.ex (w093693 i)) (w009577 b) fun _ => W.v584265
  have w133764 := w322225 b
  have w544947 := fun x => w775124 (x := x) W.w022064 fun _ => W.ex
  have w905124 : ∀ x ∈ v259673 b 𝔥, x ∈ R.T 𝔥 := fun x ⟨_, z, a, p⟩ => show R.w337609 x ∈ 𝔥 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ x fun i =>
    smul_left_injective ℂ (b.sl2 i).e_ne_zero ((b.baseSupp_apply_smul_e i _).trans
      ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1
  have key : ∀ {N}, w331343 b.A N → ∀ i j, b.A i j = -1 → ∃ k, R.ω k ≠ 0 ∧ R.ω k ⬝ᵥ μ = 0 := fun w530770 i j q => by
    obtain ⟨v, v1, v2⟩ : ∃ v, v375591 b.A v ∧ v ⬝ᵥ μ = 0 := by
      by_contra! c
      have p := m.1 _ (w013993 (w093693 i) j)
      have := c _ (w013993 (w093693 i) j)
      have := c _ (w093693 i); have := c _ (w093693 j); have := w754493 m.1 i; have := w754493 m.1 j
      simp only [w851902, single_one_vecMul, row_apply, q, single_dotProduct, abs_le] at *
      omega
    obtain ⟨k, rfl⟩ := W.ex v1
    exact ⟨k, fun z => by simpa [z] using w530770.w607493 v1, v2⟩
  have core := fun {N} (w530770 : w331343 b.A N) i j q => w816339.v537254 (R := R) red.1 (fun z a c => red.2.1 z a fun y k => by
    rw [← lie_skew, c y k, neg_zero]) (fun I _ s => (IsSimple.eq_bot_or_eq_top (⟨I, fun {x z} a => s x trivial z a⟩ : LieIdeal ℂ 𝔤)).imp
      (congrArg LieSubmodule.toSubmodule) fun z _ _ => z.ge trivial) ne ⟨w905124 μ m, (w544947 μ).2 m.1, m0⟩ (key w530770 i j q).choose_spec
  have nm : ∀ {N}, w331343 b.A N → w536022 b.A (v375591 b.A) := fun w530770 => ⟨w133764.two, w530770.pos, ⟨w530770.w607493, w530770.w156056⟩⟩
  have rc : ∀ P : (Fin r → ℤ) → Prop, (∀ i, P (Pi.single i 1)) → (∀ v i, P v → P (v - Pi.single i ((v ᵥ* b.A) i))) →
      ∀ v, v375591 b.A v → P v := fun P a c v => w749411 a c
  have is : ∀ {n} {M : Matrix (Fin n) (Fin n) ℤ}, Is b.A M → Mᵀ = M → ∃ e : Fin r ≃ Fin n, b.A = M.submatrix e e ∧
      #{k | R.ω k = 0} = n ∧ ∃ N, w331343 b.A N := fun ⟨e, q⟩ s =>
    have q' := (reindex e e).eq_symm_apply.2 q
    ⟨e, q', W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _)), w399549 w133764 (by rw [q']; exact congrArg (submatrix · e e) s)⟩
  obtain q | q | ⟨l, q⟩ := (w780238 r b.A _ w133764 (fun _ a => a.1) ⟨μ, m, m0⟩).resolve_left w085426
  · obtain ⟨e, q, c, N, w530770⟩ := is q (by decide)
    exact core w530770 (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      w647299 w924355.1 e (by rw [← q]; exact nm w530770) (by rw [← q]; exact rc) W.w022064 (fun _ => W.ex) W.inj c
      (.inl ⟨rfl, rfl, by rw [w924355.2]⟩)⟩)
  · obtain ⟨e, q, c, N, w530770⟩ := is q (by decide)
    exact core w530770 (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      w647299 w177578.1 e (by rw [← q]; exact nm w530770) (by rw [← q]; exact rc) W.w022064 (fun _ => W.ex) W.inj c
      (.inr ⟨rfl, rfl, by rw [w177578.2]⟩)⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 3 := ⟨r - 4, by omega⟩
  obtain ⟨d, w502884⟩ := w060070 (n + 1)
  generalize w933418 (n + 1) = M₀ at d w502884
  obtain ⟨e, q, -, N, w530770⟩ := is q (by rw [d, transpose_mul, transpose_transpose])
  refine core w530770 (e.symm 0) (e.symm 1) (by simp [q, CartanMatrix.D]) (.inr ?_)
  have q' : b.A = M₀.submatrix e id * (M₀.submatrix e id)ᵀ := by rw [q, d]; rfl
  have w341183 : ∀ v, (v ∘ e) ᵥ* M₀.submatrix e id = v ᵥ* M₀ := fun v => by
    rw [submatrix_vecMul_equiv, Function.comp_assoc, e.self_comp_symm]; rfl
  obtain ⟨P, p1, p2, w042049, ⟨ϖ, w182631, w682313⟩, w734003⟩ := w338832 (M := M₀.submatrix e id) (ρ := v375591 b.A) (O := w038703 b.A) (fun P ϖ m o a c => by
    rw [← q'] at c
    induction o with
    | z => exact a
    | s m i _ h => exact c m i h) (by rw [← q']; exact nm w530770) 0 fun i j => let ⟨⟨v, a⟩, w, c⟩ := w502884 i j
      ⟨⟨_, (w341183 v).trans a⟩, _, (w341183 w).trans c⟩
  have w383109 : ∀ {ϖ}, ϖ ≠ 0 ∧ w229605 (v375591 b.A) ϖ → w404317 b.A ϖ := fun a => ⟨a.1, w530770.sym.symm ▸ a.2⟩
  obtain ⟨x, x1, w838305⟩ : ∃ x ∈ v259673 b 𝔥, ¬ v033979 b.A _ x := by_contra fun c => w085426 ⟨_, w383109 w042049, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  obtain ⟨x', w862646, w023185⟩ : ∃ x ∈ v259673 b 𝔥, ¬ v033979 b.A _ x := by_contra fun c => w085426 ⟨_, w383109 w182631, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  refine ⟨{x | x ∈ R.T 𝔥 ∧ w988684 R.ω x ∧ Even (P 0 ⬝ᵥ x)}, fun _ a => a.1, ⟨x, ⟨w905124 x x1, (w544947 x).2 x1.1, (w734003 x x1.1).1 w838305⟩,
    fun z => w838305 fun _ _ _ _ => by simp [z]⟩, fun _ a => a.2.1, fun v y ⟨e, f, t⟩ x a c => ⟨sub_mem a.1 (zsmul_mem t.v779951.1 _), c, ?_⟩,
    w352507 p1 (fun x a => ⟨a.1, (w734003 x ((w544947 x).1 a.2.1)).2 a.2.2⟩) (w905124 x' w862646) (w682313 x' w862646.1 w023185)⟩
  obtain ⟨s, ρ, s1, s2, w624511⟩ := M.w406989 𝔤 H _ b _ (w383109 w042049)
  rw [dotProduct_sub, dotProduct_smul]
  refine a.2.2.sub (Even.mul_left (w484690 p1 p2 s2 (h := b.h) (fun v => ?_) (o := Pi.single ⟨0, (s1 0).2 .z⟩ 1) (by simp)
    (fun j => ?_) t.t) _)
  · rw [← q', va _ _ (w383916 (b := b) v), AddSubmonoidClass.coe_finset_sum]; rfl
  rw [← (b.sl2 j).lie_e_f, s2, (w624511 j).2, (w624511 j).1]
  refine (congrArg (· *ᵥ _) (M.w913999 w133764.two (fun m o i => (s1 _).2 (.s m i ((s1 _).1 o)))
    (fun m o => M.w930735 (w383109 w042049).2 ((s1 _).1 o)) j)).trans ?_
  rw [diagonal_mulVec_single, zero_vecMul, sub_zero, ← Pi.single_smul, smul_eq_mul]

end w581521.LT.R
