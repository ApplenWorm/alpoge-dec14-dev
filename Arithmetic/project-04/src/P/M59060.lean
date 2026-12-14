module

public import P.M74226

@[expose] public section

open Filter
namespace w357961.w080701.w705737

section w209440
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V} {B : V → V → X}
  (symm : ∀ u v, B u v = B v u) (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (w381272 : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale w381272

theorem w243533 {u v : V} (hu : u ∈ P) (w573381 : v ∈ P) (h : LinearIndependent k ![u, v]) {a : k} (ha : a ≠ 0)
    (b : k) : B (a • u + b • v) v = B u v := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [zero_smul, add_zero, scale a u v ha]
  have h' : LinearIndependent k ![a • u, b • v] := (LinearIndependent.pair_smul_smul_iff ha.isUnit hb.isUnit).2 h
  have := w381272 _ (P.smul_mem a hu) _ (P.smul_mem b w573381) h'
  rwa [symm _ (b • v), scale b v _ hb, symm _ (b • v), scale b v _ hb, symm v, symm v, scale a u v ha] at this

theorem w251882 {u v : V} (hu : u ∈ P) (w573381 : v ∈ P) (h : LinearIndependent k ![u, v]) {a b c d : k}
    (ha : a ≠ 0) (det : a * d ≠ b * c) : B (a • u + b • v) (c • u + d • v) = B u v := by
  have h' : LinearIndependent k ![v, a • u + b • v] := by
    have := LinearIndependent.pair_add_smul_add_smul_iff (a := 0) (b := 1) (c := a) (d := b) |>.2
      ⟨h, by simpa using ha.symm⟩
    simpa using this
  have e : c • u + d • v = ((a * d - b * c) / a) • v + (c / a) • (a • u + b • v) := by
    match_scalars <;> (field_simp; try ring)
  rw [← w243533 symm scale w381272 hu w573381 h ha b, symm _ v, symm, e]
  exact w243533 symm scale w381272 w573381 (P.add_mem (P.smul_mem a hu) (P.smul_mem b w573381)) h'
    (div_ne_zero (sub_ne_zero.2 det) ha) _

theorem w593109 {u v u' v' : V} (hu : u ∈ P) (w573381 : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert u' _)))
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a', b', e₁⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert u _)))
  obtain ⟨c', d', e₂⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨h₁, h₂⟩ := h.eq_of_pair (s := a' * a + b' * c) (t := a' * b + b' * d) (s' := 1) (t' := 0)
    (by rw [one_smul, zero_smul, add_zero]; refine Eq.trans ?_ e₁; module)
  obtain ⟨h₃, h₄⟩ := h.eq_of_pair (s := c' * a + d' * c) (t := c' * b + d' * d) (s' := 0) (t' := 1)
    (by rw [one_smul, zero_smul, zero_add]; refine Eq.trans ?_ e₂; module)
  have det : a * d ≠ b * c := fun e => one_ne_zero (α := k) (by
    linear_combination (a' * d' - b' * c') * e - (c' * b + d' * d) * h₁ - h₄ + (c' * a + d' * c) * h₂)
  obtain rfl | ha := eq_or_ne a 0
  · have hb : b ≠ 0 := fun e => det (by simp [e])
    rw [add_comm _ (b • v), add_comm _ (d • v), symm u v,
      w251882 symm scale w381272 w573381 hu (LinearIndependent.pair_symm_iff.1 h) hb det.symm]
  · rw [w251882 symm scale w381272 hu w573381 h ha det]
end w209440

variable {p : ℕ} [Fact p.Prime] {u v : v954643 p} {φ ψ : w042895 p}

structure w196953 (u v : v954643 p) (φ ψ : w042895 p) : Prop where
  w342715 : w736061 p φ
  w217880 : w736061 p ψ
  w229978 : φ u ≠ 0
  w026792 : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0

theorem w196953.symm (h : w196953 u v φ ψ) : w196953 v u ψ φ := ⟨h.w217880, h.w342715, h.w026792, h.w229978, h.eq₂, h.eq₁⟩

theorem w582228 {i j : ℕ} (h : i ≠ j) : w196953 (e p i) (e p j) (w864331 p i) (w864331 p j) :=
  ⟨w689043 i, w689043 j, by simp, by simp, by simp [h], by simp [h.symm]⟩

theorem w918843 {s t : OnePoint (ZMod p)} (h : s ≠ t) : w196953 (w924615 s) (w924615 t) (w953457 t) (w953457 s) :=
  ⟨w155416 t, w155416 s, mt w559240.1 h.symm, mt w559240.1 h, w559240.2 rfl,
    w559240.2 rfl⟩

theorem w915949 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> refine Submodule.mem_span_pair.2 ?_
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]

theorem w402519 (c : ZMod p) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {w924615 c, w924615 OnePoint.infty} :=
  w915949 _ _ c

theorem w109831 (c : ZMod p) :
    Submodule.span (ZMod p) {w864331 p 0, w864331 p 1} = Submodule.span (ZMod p) {w953457 OnePoint.infty, w953457 c} := by
  have e : w953457 c = -(w864331 p 1 + -c • w864331 p 0) := by
    change c • w864331 p 0 - w864331 p 1 = _
    module
  rw [Set.pair_comm, w915949 _ _ (-c), Set.pair_comm, e, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]
  rfl

theorem w196953.w155074 (h : w196953 u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : w921064 p, g.1 (e p 0) = u ∧
    g.1 (e p 1) = v ∧ w246182 g (w864331 p 0) = φ ∧ w246182 g (w864331 p 1) = ψ := by
  obtain ⟨g, hg⟩ := w921064.w911203 ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨h.w342715, h.w217880⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h.eq₁, h.eq₂])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 0).2, (hg 1).2⟩

theorem w989194 (h : LinearIndependent (ZMod p) ![u, v]) : ∃ φ ψ, w196953 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, fin, dual⟩ := w871280 _ h
  have h₁ : φ 0 u = 1 := dual 0 0
  have h₂ : φ 1 v = 1 := dual 1 1
  exact ⟨φ 0, φ 1, ⟨fin 0, fin 1, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem w212411 (hφ : w736061 p φ) (hψ : w736061 p ψ) (h : LinearIndependent (ZMod p) ![φ, ψ]) :
    ∃ u v, w196953 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨v, dual⟩ := w505824 _ h
  have h₁ : φ (v 0) = 1 := dual 0 0
  have h₂ : ψ (v 1) = 1 := dual 1 1
  exact ⟨v 0, v 1, ⟨hφ, hψ, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem w990566 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have hs : s = 0 := by simpa [h, hx] using congrArg l e
  exact ⟨hs, by simpa [hs, hy] using e⟩

theorem w196953.v255836 (h : w196953 u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  w990566 φ h.w229978 (fun e => h.w026792 (by simp [e])) h.eq₁

theorem w196953.indep' (h : w196953 u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  w990566 (LinearMap.applyₗ u) h.w229978 h.w217880.1 h.eq₂

theorem w172931 (hφ : w736061 p φ) (hu : φ u ≠ 0) (w573381 : v ≠ 0) (h : φ v = 0) : ∃ ψ, w196953 u v φ ψ := by
  obtain ⟨_, ψ, fr, -⟩ := w989194 (w990566 φ hu w573381 h)
  exact ⟨ψ, hφ, fr.w217880, hu, fr.w026792, h, fr.eq₂⟩

theorem w562061 (hφ : w736061 p φ) (hu : φ u ≠ 0) (hψ : w736061 p ψ) (h : ψ u = 0) :
    ∃ v, w196953 u v φ ψ := by
  obtain ⟨_, v, fr, -⟩ := w212411 hφ hψ (w990566 (LinearMap.applyₗ u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, fr.w026792, fr.eq₁, h⟩

theorem w232407 (hφ : w736061 p φ) (hu : φ u ≠ 0) : ∃ v ψ, w196953 u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, w172931 hφ hu (v107074 n) hn⟩

theorem w194528 (hφ : w736061 p φ) : ∃ u, φ u ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem w574513 (hu : u ≠ 0) : ∃ v φ ψ, w196953 u v φ ψ := by
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := w232407 (u := u) (w689043 n) hn
  exact ⟨v, _, ψ, h⟩

theorem w917310 (hφ : w736061 p φ) : ∃ u v ψ, w196953 u v φ ψ :=
  (w194528 hφ).imp fun _ hu => w232407 hφ hu

theorem w563071 (hφ : w736061 p φ) (w573381 : v ≠ 0) (h : φ v = 0) : ∃ u ψ, w196953 u v φ ψ :=
  (w194528 hφ).imp fun _ hu => w172931 hφ hu w573381 h

def w920708 (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (w042895 p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]

theorem w084357 {χ : w042895 p} (hχ : χ = 0 ∨ w736061 p χ) (hψ : w736061 p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', w736061 p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  have h₁ : ∀ᶠ n in atTop, χ (e p n) = 0 := hχ.elim (fun e => e ▸ .of_forall fun _ => rfl) And.right
  have h₂ : ∀ᶠ n in atTop, v n = 0 := by
    simpa only [Nat.cofinite_eq_atTop, Finsupp.mem_support_iff, not_not, Finset.mem_coe] using
      v.support.finite_toSet.eventually_cofinite_notMem
  refine eventually_atTop.1 ?_
  filter_upwards [h₁, h₂, hψ.2] with n hn w573381 w460796
  have ne : (ψ + w864331 p n) v ≠ 0 := by rwa [LinearMap.add_apply, w864331, Finsupp.lapply_apply, w573381, add_zero]
  exact ⟨hn, ψ + w864331 p n, ⟨fun e => ne (by simp [e]), (w920708 p).add_mem hψ.2 (w689043 n).2⟩, ne,
    by simp [w460796]⟩

end w357961.w080701.w705737
