import Mathlib

set_option autoImplicit false

noncomputable section
namespace w581521.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

abbrev ad (x : G) : End ℝ G := LieAlgebra.ad ℝ G x
def ev (h : G) (c : ℝ) : Submodule ℝ G := (ad h).eigenspace c
theorem w484307 {h x : G} {c : ℝ} : x ∈ ev h c ↔ ⁅h, x⁆ = c • x := End.mem_eigenspace_iff
def w858046 (h : G) : Prop := ⨆ c, ev h c = ⊤
def w397177 (h : G) (S : Submodule ℝ G) : Prop := ∀ x ∈ S, ⁅h, x⁆ ∈ S
def w481399 (S : Submodule ℝ G) : Submodule ℝ G := ⨅ s ∈ S, LinearMap.ker (ad s)
def w680479 (S : Submodule ℝ G) : Submodule ℝ G := ⨆ s ∈ S, LinearMap.range (ad s)
theorem w860166 {S : Submodule ℝ G} {x : G} : x ∈ w481399 S ↔ ∀ s ∈ S, ⁅s, x⁆ = 0 := by simp [w481399]

theorem w225065 {h x y : G} {a b : ℝ} (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) : ⁅h, ⁅x, y⁆⁆ = (a + b) • ⁅x, y⁆ := by
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul]
theorem w157936 {h h' : G} (e : ⁅h', h⁆ = 0) (c : ℝ) : w397177 h (ev h' c) := fun x hx =>
  w484307.2 (by simpa using w225065 (e.trans (zero_smul ℝ h).symm) (w484307.1 hx))
theorem w397177.v467638 {h : G} {S T : Submodule ℝ G} (a : w397177 h S) (b : w397177 h T) : w397177 h (S ⊓ T) :=
  fun x hx => ⟨a x hx.1, b x hx.2⟩
theorem w372546 {h : G} {κ : Type} {S : κ → Submodule ℝ G} (a : ∀ i, w397177 h (S i)) : w397177 h (⨆ i, S i) := fun _ hx =>
  (iSup_le fun c x hx => mem_iSup_of_mem c (a c x hx) : _ ≤ (⨆ i, S i).comap (ad h)) hx
theorem w218150 {h x : G} {a b : ℝ} (x0 : x ≠ 0) (ha : ⁅h, x⁆ = a • x) (hb : ⁅h, x⁆ = b • x) : a = b :=
  smul_left_injective ℝ x0 (ha.symm.trans hb)

theorem v022429 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} (h : ∑ i, |m i| ≤ 2) (z : ∀ i, ∃ k : ℤ, m i = k) :
    (∀ j, m j = 0) ∨ ∃ (a b : ι) (σ τ : ℝ), (σ = 1 ∨ σ = -1) ∧ (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + if j = b then τ else 0) ∧
      (∀ s : Finset ι, ∑ i ∈ s, m i = (if a ∈ s then σ else 0) + if b ∈ s then τ else 0) ∧
      ∀ l : ι → ℝ, ∑ i, l i * m i = l a * σ + l b * τ := by
  have st : ∀ m : ι → ℝ, (∀ i, ∃ k : ℤ, m i = k) → (∀ j, m j = 0) ∨ ∃ (a : ι) (σ : ℝ) (m' : ι → ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + m' j) ∧ ∑ i, |m i| = 1 + ∑ i, |m' i| ∧ ∀ i, ∃ k : ℤ, m' i = k := fun m z => by
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨a, ha⟩ := not_forall.1 n
    obtain ⟨k, hk⟩ := z a
    obtain ⟨σ, s1, s2⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ |k| = 1 + |k - σ| := by
      have : k ≠ 0 := fun e => ha (by simp [hk, e])
      rcases this.lt_or_gt with e | e
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg e, abs_of_nonpos (by omega)]; ring⟩
      · exact ⟨1, Or.inl rfl, by rw [abs_of_pos e, abs_of_nonneg (by omega)]; ring⟩
    refine ⟨a, σ, Function.update m a (k - σ : ℤ), by exact_mod_cast s1, fun j => ?_, ?_, fun i => ?_⟩
    · by_cases e : j = a <;> simp [e, hk]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← add_assoc,
        Function.update_self, hk]
      congr 1
      · exact_mod_cast s2
      · exact Finset.sum_congr rfl fun j e => by rw [Function.update_of_ne (Finset.ne_of_mem_erase e)]
    · rw [Function.update_apply]
      split_ifs
      exacts [⟨_, rfl⟩, z i]
  refine (st m z).imp_right fun ⟨a, σ, m', s1, s2, w624511, w886459⟩ => ?_
  obtain ⟨b, τ, t1, t2⟩ : ∃ (b : ι) (τ : ℝ), (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧ ∀ j, m' j = if j = b then τ else 0 := by
    rcases st m' w886459 with e | ⟨b, τ, m'', t1, t2, w823203, -⟩
    · exact ⟨a, 0, Or.inl rfl, by simpa using e⟩
    · refine ⟨b, τ, Or.inr t1, fun j => ?_⟩
      have := Finset.single_le_sum (f := fun i => |m'' i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      rw [t2, abs_nonpos_iff.1 (by linarith : |m'' j| ≤ 0), add_zero]
  simp only [t2] at s2
  exact ⟨a, b, σ, τ, s1, t1, s2, fun s => by simp [s2, Finset.sum_add_distrib],
    fun l => by simp [s2, mul_add, Finset.sum_add_distrib]⟩

variable [FiniteDimensional ℝ G]
theorem w502878 {h : G} {S P : Submodule ℝ G} (d : w858046 h) (s : w397177 h S) (H : ∀ (c : ℝ), ∀ x ∈ S, ⁅h, x⁆ = c • x → x ∈ P) :
    S ≤ P := (Submodule.eq_iSup_inf_genEigenspace (f := ad h) 1 s d).le.trans
  (iSup_le fun c x hx => H c x hx.1 (w484307.1 hx.2))

def v674267 {ι : Type} (e f : ι → G) (i : ι) : G := (-4 : ℝ) • ⁅e i, f i⁆
structure w196953 {ι : Type} [Fintype ι] (e f : ι → G) : Prop where
  w221971 : ∀ i j, ⁅e i, e j⁆ = 0
  w511031 : ∀ i j, ⁅f i, f j⁆ = 0
  w160708 : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0
  he : ∀ i, ⁅v674267 e f i, e i⁆ = (2 : ℝ) • e i
  hf : ∀ i, ⁅v674267 e f i, f i⁆ = (-2 : ℝ) • f i
  w471465 : ∀ i, w858046 (v674267 e f i)
  wt : ∀ (m : ι → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅v674267 e f i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k

omit [FiniteDimensional ℝ G] in
theorem w396352 {ι : Type} {e f : ι → G} {i : ι} {x : G} (a : ⁅e i, x⁆ = 0) (b : ⁅f i, x⁆ = 0) : ⁅v674267 e f i, x⁆ = 0 := by
  simp [v674267, a, b]

namespace w196953
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e f : ι → G} (F : w196953 e f)
def v460018 (e f : ι → G) (s : Finset ι) : G := ∑ i ∈ s, v674267 e f i
def v840495 (e f : ι → G) (l : ι → ℝ) : G := ∑ i, l i • v674267 e f i
section
omit [FiniteDimensional ℝ G] [DecidableEq ι]
omit [Fintype ι] in
theorem w498121 {m : ι → ℝ} {x : G} (h : ∀ i, ⁅v674267 e f i, x⁆ = m i • x) (s : Finset ι) :
    ⁅v460018 e f s, x⁆ = (∑ i ∈ s, m i) • x := by simp [v460018, sum_lie, h, Finset.sum_smul]
theorem w619060 {m : ι → ℝ} {x : G} (h : ∀ i, ⁅v674267 e f i, x⁆ = m i • x) (l : ι → ℝ) :
    ⁅v840495 e f l, x⁆ = (∑ i, l i * m i) • x := by simp [v840495, sum_lie, h, Finset.sum_smul, mul_smul]
include F
theorem w681963 {i j : ι} (n : i ≠ j) : ⁅v674267 e f i, e j⁆ = 0 :=
  w396352 (F.w221971 i j) (by rw [← lie_skew, F.w160708 j i n.symm, neg_zero])
theorem hf' {i j : ι} (n : i ≠ j) : ⁅v674267 e f i, f j⁆ = 0 := w396352 (F.w160708 i j n) (F.w511031 i j)
theorem w067924 (i j : ι) : ⁅v674267 e f i, v674267 e f j⁆ = 0 := by
  by_cases n : i = j
  · rw [n, lie_self]
  · conv_lhs => rw [v674267.eq_1 e f j, lie_smul, leibniz_lie, F.w681963 n, F.hf' n]
    simp
theorem w480810 (s : Finset ι) (j : ι) : ⁅v460018 e f s, v674267 e f j⁆ = 0 := by simp [v460018, sum_lie, F.w067924]
theorem w118848 (l : ι → ℝ) (j : ι) : ⁅v840495 e f l, v674267 e f j⁆ = 0 := by simp [v840495, sum_lie, F.w067924]
end
include F

theorem v777704 {S P : Submodule ℝ G} (st : ∀ i, w397177 (v674267 e f i) S)
    (H : ∀ m : ι → ℝ, ∀ x ∈ S, x ≠ 0 → (∀ i, ⁅v674267 e f i, x⁆ = m i • x) → x ∈ P) : S ≤ P := by
  have : ∀ (s : Finset ι) (S : Submodule ℝ G), (∀ i, w397177 (v674267 e f i) S) →
      (∀ m : ι → ℝ, ∀ x ∈ S, (∀ i ∈ s, ⁅v674267 e f i, x⁆ = m i • x) → x ∈ P) → S ≤ P := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun S _ H x hx => H 0 x hx (by simp)
    | insert i s _ ih =>
      refine fun S st H => w502878 (F.w471465 i) (st i) fun c x a b => ih (S ⊓ ev (v674267 e f i) c)
        (fun j => (st j).v467638 (w157936 (F.w067924 i j) c)) (fun m y hy hm => H (Function.update m i c) y hy.1 fun j hj => ?_)
        ⟨a, w484307.2 b⟩
      rw [Function.update_apply]
      split_ifs with k
      · exact k ▸ w484307.1 hy.2
      · exact hm j ((Finset.mem_insert.1 hj).resolve_left k)
  exact this Finset.univ S st fun m x a b => (eq_or_ne x 0).elim (· ▸ P.zero_mem) fun n => H m x a n fun i =>
    b i (Finset.mem_univ i)

theorem w641148 {s : Finset ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅v460018 e f s, x⁆ = c • x) : x = 0 :=
  F.v777704 (P := ⊥) (fun i => w157936 (F.w480810 s i) c) (fun m x a n b => absurd ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans (F.wt m x n b).1))
    (w218150 n (w484307.1 a) (w498121 b s) ▸ not_le.2 hc)) (w484307.2 h)

theorem w953814 {i : ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅v674267 e f i, x⁆ = c • x) : x = 0 :=
  F.w641148 (s := {i}) hc (by rwa [v460018, Finset.sum_singleton])

theorem v187697 {s : Finset ι} {c : ℝ} (hc : c = 2 ∨ c = -2) {x : G} (h : ⁅v460018 e f s, x⁆ = c • x) {j : ι} (n : j ∉ s) :
    ⁅v674267 e f j, x⁆ = 0 := F.v777704 (P := LinearMap.ker (ad (v674267 e f j))) (fun i => w157936 (F.w480810 s i) c)
  (fun m x a n0 b => by
    have k := w218150 n0 (w484307.1 a) (w498121 b s)
    have : m j = 0 := by
      rcases v022429 (F.wt m x n0 b).1 (F.wt m x n0 b).2 with z | ⟨a, b, σ, τ, s1, s2, w624511, w886459, -⟩
      · exact z j
      · rw [w886459] at k
        grind
    exact (b j).trans (by rw [this, zero_smul])) (w484307.2 h)

theorem mono {s t : Finset ι} (h : s ⊆ t) : ev (v460018 e f s) 2 ≤ ev (v460018 e f t) 2 := fun x hx => w484307.2 (by
  rw [v460018, ← Finset.sum_sdiff h, add_lie, sum_lie, Finset.sum_eq_zero fun j n =>
    F.v187697 (Or.inl rfl) (w484307.1 hx) (Finset.mem_sdiff.1 n).2, zero_add]
  exact w484307.1 hx)

theorem w721975 (s : Finset ι) : w858046 (v460018 e f s) := top_le_iff.1 (F.v777704 (fun _ _ _ => trivial) fun m _ _ _ b =>
  mem_iSup_of_mem (∑ i ∈ s, m i) (w484307.2 (w498121 b s)))

theorem w006465 {l : ι → ℝ} (w702372 : ∀ i, 0 < l i) {s : Finset ι} (up : ∀ i ∈ s, ∀ j ∉ s, l j < l i) {W : Submodule ℝ G}
    (st : ∀ i, w397177 (v674267 e f i) W) (hW : ∀ x ∈ W, x ≠ 0 → ∀ c : ℝ, ⁅v840495 e f l, x⁆ = c • x → 0 ≤ c) {z : G} (hz : z ∈ W) :
    w397177 z (ev (v460018 e f s) 2) := fun u hu => by
  rw [← lie_skew, neg_mem_iff]
  refine F.v777704 (P := (ev (v460018 e f s) 2).comap (ad u)) st (fun m x a n b => ?_) hz
  have k := hW x a n _ (w619060 b l)
  have w475049 : 0 ≤ ∑ i ∈ s, m i := by
    rcases v022429 (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, w886459, w407511⟩
    · simp [z]
    · rw [w407511] at k
      rw [w886459]
      have h1 := And.intro (w702372 a) (w702372 b)
      have h2 := fun x => up a x b
      have h3 := fun x => up b x a
      clear * - k s1 s2 h1 h2 h3
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
  have w303567 := w225065 (w484307.1 hu) (w498121 b s)
  rcases w475049.eq_or_lt with z | z
  · exact w484307.2 (by rwa [← z, add_zero] at w303567)
  · exact w484307.2 (w303567.trans (by simp [F.w641148 (lt_abs.2 (Or.inl (by linarith))) w303567]))
end w196953

structure w263970 (𝓡 : Submodule ℝ G → Prop) : Prop where
  inf : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨅ i, S i)
  sup : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨆ i, S i)
  w481399 : ∀ S, 𝓡 S → 𝓡 (w481399 S)
  w680479 : ∀ S, 𝓡 S → 𝓡 (w680479 S)

omit [FiniteDimensional ℝ G] in
theorem w263970.w159069 {𝓡 : Submodule ℝ G → Prop} (C : w263970 𝓡) {S T : Submodule ℝ G} (a : 𝓡 S) (b : 𝓡 T) : 𝓡 (S ⊓ T) :=
  inf_eq_iInf S T ▸ C.inf _ fun i => by cases i <;> assumption

theorem w196953.v343061 {r : ℕ} {e f : Fin r → G} (F : w196953 e f) {l : Fin r → ℝ} (w702372 : ∀ i, 0 < l i) (w464246 : StrictAnti l)
    {𝓡 : Submodule ℝ G → Prop} (C : w263970 𝓡) (R : ∀ c, 𝓡 (ev (w196953.v840495 e f l) c)) (s : Finset (Fin r)) :
    𝓡 (ev (w196953.v460018 e f s) 2) := by
  have off : ∀ {i j : Fin r} {c : ℝ} {x : G}, c = 2 ∨ c = -2 → ⁅v674267 e f i, x⁆ = c • x →
      ⁅v674267 e f j, x⁆ = (if j = i then c else 0) • x := fun {i j c x} hc h => by
    split_ifs with n
    · rwa [n]
    · rw [zero_smul]
      exact F.v187697 (s := {i}) hc (by rwa [w196953.v460018, Finset.sum_singleton]) (by simpa using n)
  have V : ∀ i c, c = 2 ∨ c = -2 → 𝓡 (ev (v674267 e f i) c) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro c hc
      convert C.w159069 (R (l i * c)) (C.inf (κ := {j // j < i}) _ fun j =>
        C.w159069 (C.w481399 _ (ih j j.2 2 (Or.inl rfl))) (C.w481399 _ (ih j j.2 (-2) (Or.inr rfl)))) using 1
      refine le_antisymm (fun x hx => ?_) (le_trans (b := ev (w196953.v840495 e f l) (l i * c) ⊓ ⨅ j : {j // j < i}, ev (v674267 e f j) 0)
        (inf_le_inf_left _ (iInf_mono fun j x hx => w484307.2 ?_)) (F.v777704 (fun k => (w157936 (F.w118848 l k) _).v467638
          fun x hx => (mem_iInf _).2 fun j => w157936 (F.w067924 _ _) _ x ((mem_iInf _).1 hx j)) fun m x a n b => ?_))
      · have k : ∀ j : {j // j < i}, ∀ c', c' = 2 ∨ c' = -2 → x ∈ w481399 (ev (v674267 e f j) c') := fun j c' h =>
          w860166.2 fun u hu => by
            have a1 := w225065 (w484307.1 hu) (off hc (w484307.1 hx))
            have a2 := w225065 (off h (w484307.1 hu)) (w484307.1 hx)
            rw [if_neg j.2.ne, add_zero] at a1
            rw [if_neg j.2.ne', zero_add] at a2
            by_contra n
            have := w218150 n (off h a1) a2
            rw [if_neg j.2.ne'] at this
            grind
        exact ⟨w484307.2 (by simpa using w196953.w619060 (fun j => off hc (w484307.1 hx)) l),
          (mem_iInf _).2 fun j => ⟨k j _ (Or.inl rfl), k j _ (Or.inr rfl)⟩⟩
      · rw [zero_smul]
        exact w396352 (w860166.1 hx.1 _ (w484307.2 (F.he _))) (w860166.1 hx.2 _ (w484307.2 (F.hf _)))
      · have k := w218150 n (w484307.1 a.1) (w196953.w619060 b l)
        have w450000 : ∀ j, j < i → m j = 0 := fun j h => w218150 n (b j) (w484307.1 ((mem_iInf _).1 a.2 ⟨j, h⟩))
        have : m i = c := by
          have := w702372 i
          rcases v022429 (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, w624511, -, w407511⟩
          · simp only [z, mul_zero, Finset.sum_const_zero] at k
            grind
          · rw [w407511] at k
            have h1 := And.intro (w702372 a) (w702372 b)
            have h2 := And.intro (w450000 a) (w450000 b)
            have h3 := And.intro (@w464246 i a) (@w464246 i b)
            rw [w624511, w624511] at h2
            rw [w624511]
            clear * - k s1 s2 h1 h2 h3 hc this
            rcases hc with rfl | rfl <;> rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
        exact w484307.2 (this ▸ b i)
  let K : Fin r → End ℝ G := fun j => (ad (v674267 e f j) - 1) * (ad (v674267 e f j) - 2) * ad (w196953.v840495 e f l)
  have w247873 : ∀ {m : Fin r → ℝ} {x : G}, (∀ i, ⁅v674267 e f i, x⁆ = m i • x) → ∀ j,
      K j x = ((m j - 1) * (m j - 2) * ∑ i, l i * m i) • x := fun {m x} b j => by
    simp only [K, End.mul_apply, LieAlgebra.ad_apply, w196953.w619060 b, map_smul, LinearMap.sub_apply, b, End.one_apply,
      End.ofNat_apply, lie_sub, lie_smul, lie_nsmul]
    module
  have w881715 : ∀ i j, w397177 (v674267 e f i) (LinearMap.ker (K j)) := fun i j x hx => by
    have : ⊤ ≤ LinearMap.ker (K j * ad (v674267 e f i) - ad (v674267 e f i) * K j) := F.v777704 (fun _ _ _ => trivial)
      fun m x _ _ b => by simp [b, w247873 b, smul_comm (m i)]
    simpa [show K j x = 0 from hx] using this (mem_top (x := x))
  have w702044 : ∀ j, w680479 (ev (v674267 e f j) 2) ≤ LinearMap.ker (K j) := fun j => iSup₂_le fun u hu => by
    rw [LinearMap.range_eq_map, map_le_iff_le_comap]
    refine F.v777704 (fun _ _ _ => trivial) fun m x _ n b => ?_
    have b' := fun i => w225065 (off (Or.inl rfl) (w484307.1 hu)) (b i)
    show K j ⁅u, x⁆ = 0
    rw [w247873 b', smul_eq_zero, or_iff_not_imp_right]
    intro n'
    have k : ¬ 2 < |(if j = j then (2 : ℝ) else 0) + m j| := fun h => n' (F.w953814 h (b' j))
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, lt_abs] at k ⊢
    rcases v022429 (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, w624511, -, w407511⟩
    · simp [z]
    · rw [w407511]
      have := w624511 j
      grind
  convert C.sup (κ := s × s) (fun p => if p.1 = p.2 then ev (v674267 e f p.1) 2 else w680479 (ev (v674267 e f p.1) 2) ⊓
    w680479 (ev (v674267 e f p.2) 2) ⊓ ⨆ c : {c : ℝ // 0 < c}, ev (w196953.v840495 e f l) c) fun p => ?_ using 1
  · refine le_antisymm (F.v777704 (fun i => w157936 (F.w480810 s i) _) fun m x a n b => ?_) (iSup_le fun ⟨j, k⟩ => ?_)
    · have k := w218150 n (w484307.1 a) (w196953.w498121 b s)
      have w059037 : ∀ j, m j = 1 → x ∈ w680479 (ev (v674267 e f j) 2) := fun j h => mem_iSup_of_mem (e j)
        (mem_iSup_of_mem (w484307.2 (F.he j)) ⟨(-4 : ℝ) • ⁅f j, x⁆, by
          have := b j
          rw [h, one_smul, v674267, smul_lie, lie_lie, F.w953814 (by rw [h]; norm_num) (w225065 (F.he j) (b j)), lie_zero,
            sub_zero] at this
          simpa using this⟩)
      rcases v022429 (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, w624511, w886459, w407511⟩
      · simp [z] at k
      · rw [w886459] at k
        obtain ⟨h1, h2, rfl, rfl⟩ : a ∈ s ∧ a' ∈ s ∧ σ = 1 ∧ τ = 1 := by grind
        refine mem_iSup_of_mem (⟨a, h1⟩, ⟨a', h2⟩) ?_
        have := w624511 a
        have := w624511 a'
        simp only [Subtype.mk.injEq]
        split_ifs with q
        · exact w484307.2 ((b a).trans (by congr 1; grind))
        · exact ⟨⟨w059037 a (by grind), w059037 a' (by grind)⟩, mem_iSup_of_mem ⟨∑ i, l i * m i, by
            rw [w407511]; linarith [w702372 a, w702372 a']⟩ (w484307.2 (w196953.w619060 b l))⟩
    · dsimp only
      split_ifs with q
      · exact le_trans (by rw [w196953.v460018, Finset.sum_singleton]) (F.mono (Finset.singleton_subset_iff.2 j.2))
      refine (inf_le_inf_right _ (inf_le_inf (w702044 j) (w702044 k))).trans (F.v777704 (fun i => ((w881715 i j).v467638 (w881715 i k)).v467638
        (w372546 fun c => w157936 (F.w118848 l i) _))
        fun m x a n b => w484307.2 ((w196953.w498121 b s).trans ?_))
      have c0 : ∑ i, l i * m i ≠ 0 := fun z => n (disjoint_def.1 ((ad (w196953.v840495 e f l)).eigenspaces_iSupIndep 0) x
        (w484307.2 (z ▸ w196953.w619060 b l)) (SetLike.le_def.1 (iSup_le fun c : {c : ℝ // 0 < c} => le_iSup₂_of_le
          (f := fun j (_ : j ≠ 0) => ev (w196953.v840495 e f l) j) c.1 c.2.ne' le_rfl) a.2))
      have w456038 := (mul_eq_zero.1 ((smul_eq_zero.1 ((w247873 b j).symm.trans a.1.1)).resolve_right n)).resolve_right c0
      have w475049 := (mul_eq_zero.1 ((smul_eq_zero.1 ((w247873 b k).symm.trans a.1.2)).resolve_right n)).resolve_right c0
      congr 1
      rcases v022429 (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, w624511, w886459, -⟩
      · simp [z] at w456038
      · rw [w886459]
        have := w624511 j
        have := w624511 k
        have := j.2
        have := k.2
        have : j.1 ≠ k.1 := fun h => q (Subtype.ext h)
        grind
  · have v := fun i => V i 2 (Or.inl rfl)
    split_ifs
    exacts [v _, C.w159069 (C.w159069 (C.w680479 _ (v _)) (C.w680479 _ (v _))) (C.sup _ fun c => R _)]

end w581521.N.A
