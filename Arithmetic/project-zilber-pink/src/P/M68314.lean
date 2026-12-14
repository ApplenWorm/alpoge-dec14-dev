import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.LT.M
open Matrix LieAlgebra LieSubalgebra Set Module
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L M : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {A : Matrix ι ι ℤ} {e f : ι → L} {E F : ι → M}

structure v667774 (A : Matrix ι ι ℤ) (e f : ι → L) : Prop where
  he : ∀ i j, ⁅⁅e j, f j⁆, e i⁆ = A i j • e i
  hf : ∀ i j, ⁅⁅e j, f j⁆, f i⁆ = -A i j • f i
  w160708 : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0
abbrev v657442 (e f : ι → L) : LieSubalgebra ℂ L := lieSpan ℂ L (range e ∪ range f)
def w684624 (e f : ι → L) : LieSubalgebra ℂ L where
  carrier := {x | ∀ i, ⁅x, e i⁆ = 0 ∧ ⁅x, f i⁆ = 0}
  add_mem' a b i := by simp [a i, b i]
  zero_mem' i := by simp
  smul_mem' c x a i := by simp [a i]
  lie_mem' a b i := by simp [a i, b i]
omit [Fintype ι] [DecidableEq ι] in
theorem w766058 {z y : L} (a : z ∈ w684624 e f) (b : y ∈ v657442 e f) : ⁅z, y⁆ = 0 := by
  induction b using lieSpan_induction with
  | mem y m => rcases m with ⟨i, rfl⟩ | ⟨i, rfl⟩; exacts [(a i).1, (a i).2]
  | zero => simp
  | add _ _ _ _ u v => simp [u, v]
  | smul _ _ _ u => simp [u]
  | lie _ _ _ _ u v => rw [leibniz_lie, u, v]; simp
omit [Fintype ι] [DecidableEq ι] in
theorem e721402 (i : ι) : e i ∈ v657442 e f ∧ f i ∈ v657442 e f := ⟨subset_lieSpan (.inl ⟨i, rfl⟩), subset_lieSpan (.inr ⟨i, rfl⟩)⟩
omit [Fintype ι] [DecidableEq ι] in
theorem v777704 (W : Submodule ℂ L) (a : ∀ i, e i ∈ W ∧ f i ∈ W) (b : ∀ i, ∀ x ∈ W, ⁅e i, x⁆ ∈ W ∧ ⁅f i, x⁆ ∈ W) {y : L}
    (m : y ∈ v657442 e f) : y ∈ W ∧ ∀ x ∈ W, ⁅y, x⁆ ∈ W := by
  induction m using lieSpan_induction with
  | mem y m =>
    rcases m with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [⟨(a i).1, fun x k => (b i x k).1⟩, ⟨(a i).2, fun x k => (b i x k).2⟩]
  | zero => simp
  | add _ _ _ _ u v => exact ⟨add_mem u.1 v.1, fun x k => by rw [add_lie]; exact add_mem (u.2 x k) (v.2 x k)⟩
  | smul _ _ _ u => exact ⟨W.smul_mem _ u.1, fun x k => by rw [smul_lie]; exact W.smul_mem _ (u.2 x k)⟩
  | lie _ _ _ _ u v => exact ⟨u.2 _ v.1, fun x k => by rw [lie_lie]; exact sub_mem (u.2 _ (v.2 x k)) (v.2 _ (u.2 x k))⟩
theorem w946838 (K : Type) [Field K] [CharZero K] (d : A.det ≠ 0) : (A.map (Int.cast : ℤ → K)).det ≠ 0 := by
  rw [← Int.cast_det]; exact_mod_cast d
theorem w333840 {K : Type} [Field K] [CharZero K] (d : A.det ≠ 0) (v : ι → K) : ∃ c : ι → K, ∀ i, ∑ j, A i j * c j = v i :=
  ⟨(A.map (Int.cast : ℤ → K))⁻¹ *ᵥ v, fun i => congrFun ((mulVec_mulVec v (A.map (Int.cast : ℤ → K)) _).trans (by
    rw [mul_nonsing_inv _ (w946838 K d).isUnit, one_mulVec])) i⟩
theorem v498858 {h : L} {κ : Type} {e : κ → L} (a : ∀ i, ⁅h, e i⁆ = e i) {x : L} (m : x ∈ lieSpan ℂ L (range e)) : ∃ y : L, ⁅h, y⁆ = x := by
  let W := Submodule.span ℂ {x : L | ∃ k : ℕ, ⁅h, x⁆ = (k + 1 : ℂ) • x}
  have w : W ≤ LinearMap.range (ad ℂ L h) := Submodule.span_le.2 fun x ⟨k, q⟩ => ⟨(k + 1 : ℂ)⁻¹ • x, by
    rw [ad_apply, lie_smul, q, inv_smul_smul₀ (Nat.cast_add_one_ne_zero k)]⟩
  refine w (lieSpan_le (K := ⟨W, fun {x y} u v => ?_⟩).2 ?_ m)
  · refine Submodule.span_induction₂ (p := fun x y _ _ => ⁅x, y⁆ ∈ W) ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ u v
    · rintro x y ⟨k, p⟩ ⟨l, q⟩
      exact Submodule.subset_span ⟨k + l + 1, by rw [leibniz_lie, p, q, smul_lie, lie_smul, ← add_smul]; congr 1; push_cast; ring⟩
    · exact fun _ _ _ _ _ _ u v => by rw [add_lie]; exact add_mem u v
    · exact fun _ _ _ _ _ _ u v => by rw [lie_add]; exact add_mem u v
    · exact fun _ _ _ _ _ u => by rw [smul_lie]; exact W.smul_mem _ u
    · exact fun _ _ _ _ _ u => by rw [lie_smul]; exact W.smul_mem _ u
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨0, by simp [a]⟩

namespace v667774
variable (r : v667774 A e f)
include r
omit [Fintype ι] [DecidableEq ι] [LieAlgebra ℂ L] in
theorem v674267 (i j : ι) : ⁅⁅e j, f j⁆, ⁅e i, f i⁆⁆ = 0 := by
  rw [leibniz_lie, r.he, r.hf, zsmul_lie, lie_zsmul, neg_smul, add_neg_cancel]
omit [DecidableEq ι] in
theorem w654577 (c : ι → ℂ) (i : ι) : ⁅∑ j, c j • ⁅e j, f j⁆, e i⁆ = (∑ j, A i j * c j) • e i ∧
    ⁅∑ j, c j • ⁅e j, f j⁆, f i⁆ = -(∑ j, A i j * c j) • f i := by
  simp only [sum_lie, smul_lie, r.he, r.hf, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Finset.sum_smul, Int.cast_neg, mul_neg,
    Finset.sum_neg_distrib, mul_comm, and_self]
theorem v665726 (d : A.det ≠ 0) (ne : ∀ i, e i ≠ 0) {c : ι → ℂ} (z : ∀ i, ⁅∑ j, c j • ⁅e j, f j⁆, e i⁆ = 0) : c = 0 :=
  eq_zero_of_mulVec_eq_zero (w946838 ℂ d) (funext fun i => (smul_eq_zero.1 ((r.w654577 c i).1.symm.trans (z i))).resolve_right (ne i))
variable [FiniteDimensional ℂ L] (d : A.det ≠ 0) (t : ∀ i, A i i = 2) (ne : ∀ i, e i ≠ 0)
include d t ne
theorem w609898 (top : v657442 e f = ⊤) (I : Submodule ℂ L) (hI : ∀ x : L, ∀ y ∈ I, ⁅x, y⁆ ∈ I)
    (z : ∀ c : ι → ℂ, ∑ j, c j • ⁅e j, f j⁆ ∈ I → c = 0) (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (inv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) :
    ∀ x ∈ I, ∀ y, B x y = 0 := by
  have li : LinearIndependent ℂ fun j => ⁅e j, f j⁆ := Fintype.linearIndependent_iff.2 fun c q =>
    congrFun (z c (q ▸ zero_mem _))
  let b : LieAlgebra.Basis ι (lieSpan ℂ L (range fun j => ⁅e j, f j⁆)) := ⟨A, _, e, f, rfl, top, li, nondegenerate_of_det_ne_zero d,
    fun i => ⟨li.ne_zero i, rfl, by simp [r.he, t, two_smul], by simp [r.hf, t, two_smul]⟩, fun i j => r.v674267 j i, r.he, r.hf, r.w160708⟩
  obtain ⟨c, hc⟩ := w333840 d (1 : ι → ℂ)
  set h := ∑ j, c j • ⁅e j, f j⁆
  let H := Submodule.span ℂ (range fun j => ⁅e j, f j⁆)
  have w456038 : H ≤ LinearMap.ker (ad ℂ L h) := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩; simp only [h, SetLike.mem_coe, LinearMap.mem_ker, ad_apply, sum_lie, smul_lie, r.v674267, smul_zero,
      Finset.sum_const_zero])
  have w475049 : H ⊔ LinearMap.range (ad ℂ L h) = ⊤ := by
    have := congrArg LieSubmodule.toSubmodule b.iSup_cartan_borelLower_borelUpper_eq_top
    rw [LieSubmodule.iSup_toSubmodule] at this
    refine eq_top_iff.2 (this.ge.trans (iSup_le fun i => ?_))
    fin_cases i
    · exact b.coe_cartan_eq_span.le.trans le_sup_left
    · refine le_trans (fun x m => ?_) le_sup_right
      obtain ⟨y, rfl⟩ := v498858 (h := -h) (e := f) (fun i => by rw [neg_lie, (r.w654577 c i).2, hc]; simp) m
      exact ⟨-y, by simp⟩
    · exact le_trans (fun x m => v498858 (e := e) (fun i => by rw [(r.w654577 c i).1, hc]; simp) m) le_sup_right
  have w303567 : H = LinearMap.ker (ad ℂ L h) := Submodule.eq_of_le_of_finrank_le w456038 (by
    have a := Submodule.finrank_add_le_finrank_add_finrank H (LinearMap.range (ad ℂ L h))
    have := (ad ℂ L h).finrank_range_add_finrank_ker
    rw [w475049, finrank_top] at a
    omega)
  have w824431 : Function.Surjective ((ad ℂ L h).restrict (hI h)) := LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun x q => by
      obtain ⟨c, a⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (w303567.ge (show x.1 ∈ LinearMap.ker (ad ℂ L h) from congrArg Subtype.val q))
      exact Subtype.ext (by rw [← a, z c (a ▸ x.2)]; simp))
  have w353047 : ∀ x ∈ I, ∀ y ∈ H, B x y = 0 := fun x m y u => by
    obtain ⟨w, q⟩ := w824431 ⟨x, m⟩
    rw [← show ⁅h, w.1⁆ = x from congrArg Subtype.val q, ← lie_skew, map_neg, LinearMap.neg_apply, inv,
      show ⁅h, y⁆ = 0 from w456038 u, map_zero, neg_zero]
  intro x m y
  obtain ⟨u, hu, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (w475049.ge (Submodule.mem_top (x := y)))
  rw [map_add, w353047 x m u hu, zero_add, ad_apply, ← lie_skew, map_neg, ← inv, ← lie_skew, w353047 _ (neg_mem (hI w x m)) h
    (w303567.ge (lie_self h)), neg_zero]
theorem v407508 (I : Submodule ℂ L) (hI : ∀ x ∈ v657442 e f, ∀ y ∈ v657442 e f, y ∈ I → ⁅x, y⁆ ∈ I)
    (z : ∀ c : ι → ℂ, ∑ j, c j • ⁅e j, f j⁆ ∈ I → c = 0) (B : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) (inv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) :
    ∀ x ∈ v657442 e f, x ∈ I → ∀ y ∈ v657442 e f, B x y = 0 := fun x a b y c => by
  refine w609898 (L := v657442 e f) (e := fun i => ⟨e i, (e721402 i).1⟩) (f := fun i => ⟨f i, (e721402 i).2⟩) ⟨fun i j => Subtype.ext (r.he i j),
    fun i j => Subtype.ext (r.hf i j), fun i j n => Subtype.ext (r.w160708 i j n)⟩ d t (fun i q => ne i (congrArg Subtype.val q))
    (Eq.trans (congrArg (lieSpan ℂ _) ?_) lieSpan_lieSpan_coe_preimage) (I.comap (v657442 e f).incl.toLinearMap)
    (fun x y => hI _ x.2 _ y.2) (fun c q => z c ?_)
    (B.compl₁₂ (v657442 e f).incl.toLinearMap (v657442 e f).incl.toLinearMap) (fun x y z => inv x.1 y.1 z.1) ⟨x, a⟩ b ⟨y, c⟩
  · ext; simp [Subtype.ext_iff]
  · rw [Submodule.mem_comap, map_sum] at q; exact q
theorem hom [FiniteDimensional ℂ M] (r' : v667774 A E F) (B : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (inv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (nd : ∀ x ∈ v657442 E F, (∀ y ∈ v657442 E F, B x y = 0) → x = 0) (top : ∀ x, ∃ y ∈ v657442 e f, x - y ∈ w684624 e f) :
    ∃ ρ : L →ₗ⁅ℂ⁆ M, (∀ i, ρ (e i) = E i ∧ ρ (f i) = F i) ∧ ∀ x ∈ w684624 e f, ρ x = 0 := by
  let P := v657442 (fun i => (e i, E i)) fun i => (f i, F i)
  have p1 : P.map (LieHom.fst ℂ L M) = v657442 e f := by rw [map_lieSpan, image_union, ← range_comp, ← range_comp]; rfl
  have p2 : P.map (LieHom.snd ℂ L M) = v657442 E F := by rw [map_lieSpan, image_union, ← range_comp, ← range_comp]; rfl
  have w087246 : ∀ p ∈ P, p.1 ∈ v657442 e f := fun p a => p1.le ⟨p, a, rfl⟩
  have k : ∀ p ∈ P, p.1 ∈ w684624 e f → p.2 = 0 := fun p a b => nd _ (p2.le ⟨p, a, rfl⟩) fun y m => by
    obtain ⟨q, u, rfl⟩ := p2.ge m
    refine v407508 (L := L × M) ⟨fun i j => Prod.ext (r.he i j) (r'.he i j), fun i j => Prod.ext (r.hf i j) (r'.hf i j),
      fun i j n => Prod.ext (r.w160708 i j n) (r'.w160708 i j n)⟩ d t (fun i q => ne i (congrArg Prod.fst q))
      ((w684624 e f).toSubmodule.comap (LinearMap.fst ℂ L M)) (fun x a y _ b => ?_) (fun c q => r.v665726 d ne fun i => ?_)
      (B.compl₁₂ (LinearMap.snd ℂ L M) (LinearMap.snd ℂ L M)) (fun x y z => inv _ _ _) p a b q u
    · change ⁅x.1, y.1⁆ ∈ w684624 e f
      rw [← lie_skew, w766058 (z := y.1) b (w087246 x a), neg_zero]; exact zero_mem _
    · simpa only [map_sum] using! (q i).1
  let G : L → M → Prop := fun x Y => ∃ y, (y, Y) ∈ P ∧ x - y ∈ w684624 e f
  have ex : ∀ x, ∃ Y, G x Y := fun x => by
    obtain ⟨y, a, b⟩ := top x
    obtain ⟨q, u, rfl⟩ := p1.ge a
    exact ⟨q.2, q.1, u, b⟩
  choose ρ g a b using ex
  have u : ∀ x Y, G x Y → ρ x = Y := fun x Y ⟨y, a', b'⟩ => sub_eq_zero.1 (k _ (sub_mem (a x) a') (by
    simpa using sub_mem b' (b x)))
  refine ⟨⟨⟨⟨ρ, fun x y => u _ _ ⟨_, add_mem (a x) (a y), by rw [add_sub_add_comm]; exact add_mem (b x) (b y)⟩⟩,
    fun c x => u _ _ ⟨_, P.smul_mem c (a x), by rw [← smul_sub]; exact (w684624 e f).smul_mem c (b x)⟩⟩,
    fun {x y} => u _ _ ⟨_, P.lie_mem (a x) (a y), ?_⟩⟩, fun i => ⟨u _ _ ⟨_, (e721402 i).1, by simp⟩, u _ _ ⟨_, (e721402 i).2, by simp⟩⟩,
    fun x m => u _ _ ⟨0, zero_mem P, by simpa using m⟩⟩
  have s := w766058 (b x) (w087246 _ (a y))
  have s' := w766058 (b y) (w087246 _ (a x))
  rw [← lie_skew, neg_eq_zero] at s'
  convert (w684624 e f).lie_mem (b x) (b y) using 1
  rw [sub_lie, s', sub_zero, lie_sub, sub_eq_zero.1 ((sub_lie _ _ _).symm.trans s)]
end v667774

attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder in
theorem v667774.v416055 [FiniteDimensional ℂ L] (r : v667774 A e f) (d : A.det ≠ 0) (t : ∀ i, A i i = 2) (ne : ∀ i, e i ≠ 0) {κ : Type}
    [Fintype κ] [DecidableEq κ] {E F : ι → Matrix κ κ ℂ} (r' : v667774 A E F) (s : ∀ i, (E i)ᴴ = F i)
    (top : ∀ x, ∃ y ∈ v657442 e f, x - y ∈ w684624 e f) : ∃ ρ : L →ₗ[ℂ] Matrix κ κ ℂ, (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ i, ρ (e i) = E i ∧ ρ (f i) = F i) ∧ ∀ x ∈ w684624 e f, ρ x = 0 := by
  refine (r.hom d t ne r' ((LinearMap.mul ℂ _).compr₂ (traceLinearMap κ ℂ ℂ)) (fun x y z => by
    simp only [Ring.lie_def, LinearMap.compr₂_apply, LinearMap.mul_apply', traceLinearMap_apply, sub_mul, mul_sub, trace_sub,
      mul_assoc, trace_mul_comm y]) (fun x m q => trace_mul_conjTranspose_self_eq_zero_iff.1 (q _ ?_)) top).elim fun ρ h =>
      ⟨ρ.toLinearMap, ρ.map_lie, h⟩
  clear q
  induction m using lieSpan_induction with
  | mem y m =>
    rcases m with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [s i ▸ (e721402 i).2, by rw [← s, conjTranspose_conjTranspose]; exact (e721402 i).1]
  | zero => simp
  | add _ _ _ _ u v => rw [conjTranspose_add]; exact add_mem u v
  | smul _ _ _ u => rw [conjTranspose_smul]; exact LieSubalgebra.smul_mem _ _ u
  | lie _ _ _ _ u v => simpa only [Ring.lie_def, conjTranspose_sub, conjTranspose_mul] using lie_mem _ v u

variable {s : Finset (ι → ℤ)} {ϖ : ι → ℤ}
def w842049 (s : Finset (ι → ℤ)) (i : ι) : Matrix s s ℂ := of fun m m' => if m'.1 = m.1 + Pi.single i 1 then 1 else 0
theorem w094302 (i : ι) : (w842049 s i)ᴴ = (w842049 s i)ᵀ := Matrix.ext fun m m' => by simp [w842049, apply_ite star]
theorem v231836 (a b : ι → ℤ) : ∑ k : s, (if k.1 = a then 1 else 0) * (if k.1 = b then 1 else 0 : ℂ) =
    if a ∈ s ∧ a = b then 1 else 0 := by
  rw [Finset.sum_coe_sort s fun k => (if k = a then 1 else 0) * (if k = b then 1 else 0 : ℂ)]
  by_cases q : a = b
  · simp [q]
  · simp [q, Ne.symm q]
theorem w821629 (i j : ι) (m m' : s) : ⁅w842049 s i, (w842049 s j)ᵀ⁆ m m' = if m.1 + Pi.single i 1 = m'.1 + Pi.single j 1 then
    (if m.1 + Pi.single i 1 ∈ s then 1 else 0) - if m.1 - Pi.single j 1 ∈ s then 1 else 0 else 0 := by
  have := v231836 (s := s) (m.1 - Pi.single j 1) (m'.1 - Pi.single i 1)
  simp only [eq_sub_iff_add_eq, @eq_comm _ (_ + _), sub_add_eq_add_sub] at this
  simp only [Ring.lie_def, Matrix.sub_apply, mul_apply, transpose_apply, w842049, of_apply, v231836, this, sub_eq_iff_eq_add]
  by_cases q : m.1 + Pi.single i 1 = m'.1 + Pi.single j 1 <;> simp only [q, and_true, and_false, if_true, if_false, add_zero, sub_add_cancel]
theorem w406458 (m : ι → ℤ) (i j : ι) : (ϖ - (m + Pi.single i 1) ᵥ* A) j = (ϖ - m ᵥ* A) j - A i j := by
  simp [add_vecMul, sub_sub]
section
variable (t : ∀ i, A i i = 2) (n : ∀ i j, i ≠ j → A i j ≤ 0) (w785338 : ∀ m ∈ s, ∀ i, m + Pi.single i ((ϖ - m ᵥ* A) i) ∈ s)
  (w236842 : ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1)
include t w785338 w236842
theorem up {m : ι → ℤ} (a : m ∈ s) (i : ι) : (m + Pi.single i 1 ∈ s ↔ (ϖ - m ᵥ* A) i = 1) ∧
    (m - Pi.single i 1 ∈ s ↔ (ϖ - m ᵥ* A) i = -1) := by
  have b := abs_le.1 (w236842 m a i)
  refine ⟨⟨fun q => ?_, fun q => q ▸ w785338 m a i⟩, fun q => ?_, fun q => by rw [sub_eq_add_neg, ← Pi.single_neg, ← q]; exact w785338 m a i⟩
  · have := abs_le.1 (w236842 _ q i)
    rw [w406458, t] at this; omega
  · have := abs_le.1 (w236842 _ q i)
    have w := w406458 (A := A) (ϖ := ϖ) (m - Pi.single i 1) i i
    rw [sub_add_cancel, t] at w; omega
theorem w913999 (i : ι) : ⁅w842049 s i, (w842049 s i)ᵀ⁆ = diagonal fun m : s => (((ϖ - m.1 ᵥ* A) i : ℤ) : ℂ) := Matrix.ext fun m m' => by
  have b := abs_le.1 (w236842 m m.2 i)
  simp only [w821629, up t w785338 w236842 m.2 i, add_left_inj, diagonal_apply, Subtype.ext_iff]
  generalize (ϖ - m.1 ᵥ* A) i = w at b
  obtain ⟨b, c⟩ := b
  interval_cases w <;> simp
include n
theorem w280824 : v667774 A (w842049 s) fun i => (w842049 s i)ᵀ := by
  have he : ∀ i j, ⁅⁅w842049 s j, (w842049 s j)ᵀ⁆, w842049 s i⁆ = A i j • w842049 s i := fun i j => Matrix.ext fun m m' => by
    rw [w913999 t w785338 w236842]
    simp only [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal, w842049, of_apply, Matrix.smul_apply]
    split_ifs with q
    · rw [q, w406458]; simp
    · simp
  refine ⟨he, fun i j => ?_, fun i j d => Matrix.ext fun m m' => ?_⟩
  · have := congrArg transpose (he i j)
    rw [w913999 t w785338 w236842] at this ⊢
    rw [neg_smul, ← transpose_smul, ← this]
    simp [Ring.lie_def]
  · rw [w821629]
    split_ifs with q a b b <;> try simp
    all_goals
      have x := fun k => congrArg (fun v => (ϖ - v ᵥ* A) k) q
      have y := x i
      have z := x j
      simp only [w406458, t] at y z
      have := abs_le.1 (w236842 _ m.2 i); have := abs_le.1 (w236842 _ m.2 j); have := abs_le.1 (w236842 _ m'.2 i)
      have := abs_le.1 (w236842 _ m'.2 j); have := n i j d; have := n j i d.symm
      rw [(up t w785338 w236842 m.2 _).1] at a; rw [(up t w785338 w236842 m.2 _).2] at b
      omega
end
end w581521.LT.M
