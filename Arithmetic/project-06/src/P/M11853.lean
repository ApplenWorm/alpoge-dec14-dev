module

public import P.M72098

@[expose] public section

noncomputable section
namespace w357961.v982146
open v747052 Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

inductive v973332 (M : v747052.{u} R) : Type u
  | w644784 (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → v973332 M) (j : Fin m) : v973332 M

structure v114051 (M : v747052.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → v973332 M

variable {M : v747052.{u} R}

def v973332.depth : v973332 M → ℕ
  | .w644784 _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def v973332.v324344 : v973332 M → v114051 M
  | .w644784 n m T x _ => ⟨n, m, T, x⟩

namespace v114051
variable (g : v114051 M)

def w644784 (j : Fin g.m) : v973332 M := .w644784 g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

def v489398 : Submodule R (v973332 M → M.W) := pull (Sum.elim g.x g.w644784) g.T

def pre : Submodule R (v973332 M → M.W) := pull g.x (g.T.map (w996693 R Sum.inl))

@[simp] theorem w079190 (j : Fin g.m) : (g.w644784 j).v324344 = g := rfl

theorem w702734 : Injective g.w644784 := fun _ _ h => by simpa [w644784] using h

theorem w031960 (i : Fin g.n) : (g.x i).v324344.depth < g.depth := by
  have h : (g.x i).depth = (g.x i).v324344.depth + 1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def v926624 : Set (v973332 M) := {a | a.v324344 ≠ g}

variable {g} {h : v114051 M}

theorem w421810 (hd : h.depth ≤ g.depth) : range h.x ⊆ g.v926624 := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.w031960 i) (not_lt.2 hd)

theorem w205406 (hd : h.depth ≤ g.depth) (w713276 : h ≠ g) : w662836 M g.v926624 h.v489398 :=
  w067303 (by rw [Sum.range_eq]; exact union_subset (w421810 hd) (range_subset_iff.2 fun _ => w713276)) _

end v114051

variable (c : M.v341837)

def conj (G : Finset (v114051 M)) : Submodule R (v973332 M → M.W) := G.inf v114051.v489398

theorem w348517 {G H : Finset (v114051 M)} (h : G ⊆ H) : conj H ≤ conj G := Finset.inf_mono h

def w767388 (G : Finset (v114051 M)) : Prop := ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (v114051 M)} {A B : Submodule R (v973332 M → M.W)}

theorem w767388.v005054 [DecidableEq (v114051 M)] (hG : w767388 c G) (hH : w767388 c H) : w767388 c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).v571030 (w348517 (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).v571030 (w348517 (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem w767388.v354434 [DecidableEq (v114051 M)] (hG : w767388 c G) {g : v114051 M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : w767388 c (insert g G) := by
  intro h hh
  refine Le.v571030 ?_ (w348517 (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh

theorem w767388.v442461 (hG : w767388 c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : w767388 c H := by
  refine fun h hh => (hG h (hHG hh)).v571030 (w348517 fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩

theorem w767388.v856598 [DecidableEq (v114051 M)] (hG : w767388 c G) {g : v114051 M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : w662836 M g.v926624 A) (h : Le c (conj G) A) : Le c (conj (G.erase g)) A := by
  have hC : w662836 M g.v926624 (conj (G.erase g)) := w432865 _ fun h hh =>
    v114051.w205406 (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e : conj G = conj (G.erase g) ⊓ g.v489398 := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).v571030 <| w348517 fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Le.elim hC hA (v114051.w421810 le_rfl) g.w702734 (fun j h => h rfl) (e ▸ h)
  exact (hC.v283549.v467638 hpre).trans key

theorem w767388.w905944 (hG : w767388 c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → w662836 M g.v926624 A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | w713276
    · exact h.v571030 (w348517 (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image v114051.depth w713276
      obtain ⟨hg, w429106⟩ := Finset.mem_sdiff.1 hg
      have w098429 : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases w121855 : k ∈ H
        · exact hd g hg w429106 k w121855
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, w121855⟩)
      have hsub := Finset.erase_subset g G
      have w926297 : w767388 c (G.erase g) := hG.v442461 hsub fun k hk hn l hl => by
        obtain rfl : k = g := by_contra fun w713276 => hn (Finset.mem_erase.2 ⟨w713276, hk⟩)
        exact w098429 l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) w926297 (Finset.subset_erase.2 ⟨hHG, w429106⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.v856598 hg w098429 (hA g hg w429106) h)

def w165908 (c : M.v341837) (A : Submodule R (v973332 M → M.W)) : Prop := ∃ G, w767388 c G ∧ Le c (conj G) A

theorem w439677 : w165908 c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), w861664⟩

theorem w165908.w548706 (h : w165908 c A) (hAB : Le c A B) : w165908 c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩

theorem w165908.mono (h : w165908 c A) (hAB : A ≤ B) : w165908 c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.v640685 hAB⟩

theorem w165908.v467638 (hA : w165908 c A) (hB : w165908 c B) : w165908 c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.v005054 hH, (hA.v571030 (w348517 Finset.subset_union_left)).v467638
    (hB.v571030 (w348517 Finset.subset_union_right))⟩

theorem w056725 {g : v114051 M} (hg : g ∈ G) : Le c (conj G) g.v489398 :=
  (w067303 (subset_univ _) g.T).v283549.v571030 (Finset.inf_le hg)

theorem w165908.v489398 {g : v114051 M} (h : w165908 c g.pre) : w165908 c g.v489398 := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.v354434 (hG.w905944 (Finset.filter_subset _ _) ?_ ?_ h),
    w056725 (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have w105152 : ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 w105152)
  · intro k hk hn
    exact w067303 (v114051.w421810 (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _

theorem w165908.v911530 {g : v114051 M} (hg : g.n = 0) (hA : w662836 M (range g.w644784) A) (h : w165908 c A) : Le c g.v489398 A := by
  classical
  have : IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd : g.depth = 0 := by simp [v114051.depth]
  have hpre : g.pre = ⊤ := top_unique fun ω _ => by
    rw [v114051.pre, w289756, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG' : w767388 c (insert g G) := hG.v354434 (hpre ▸ w861664)
  have key := hG'.w905944 (H := {g}) (by simp) (by simp [hd]) ?_ (h.v571030 (w348517 (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))

end w357961.v982146
