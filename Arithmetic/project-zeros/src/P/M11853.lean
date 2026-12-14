module

public import P.M72098

@[expose] public section

noncomputable section
namespace w357961.v982146
open v747052 Function Set
universe u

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

private theorem w716658 (v : v973332 M) : v.v324344.depth + 1 = v.depth := by
  cases v; rfl

def v489398 : Submodule R (v973332 M → M.W) := pull (Sum.elim g.x g.w644784) g.T

def pre : Submodule R (v973332 M → M.W) := pull g.x (g.T.map (w996693 R Sum.inl))

@[simp] theorem w079190 (j : Fin g.m) : (g.w644784 j).v324344 = g := rfl

theorem w702734 : Injective g.w644784 := by
  intro a b hab
  simpa [w644784] using hab

theorem w031960 (i : Fin g.n) : (g.x i).v324344.depth < g.depth :=
  (w716658 (g.x i)).trans_le (Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def v926624 : Set (v973332 M) := {a | a.v324344 ≠ g}

variable {g} {h : v114051 M}

theorem w421810 (hd : h.depth ≤ g.depth) : range h.x ⊆ g.v926624 := by
  rintro _ ⟨i, rfl⟩ (e : _ = g)
  exact (hd.trans_lt (e ▸ w031960 h i)).false

theorem w205406 (hd : h.depth ≤ g.depth) (w713276 : h ≠ g) : w662836 M g.v926624 h.v489398 :=
  w067303 (by rintro _ ⟨i | j, rfl⟩; exacts [w421810 hd ⟨i, rfl⟩, w713276]) _

end v114051

variable (c : M.v341837)

def conj (G : Finset (v114051 M)) : Submodule R (v973332 M → M.W) := G.inf v114051.v489398

theorem w348517 {G H : Finset (v114051 M)} (h : G ⊆ H) : conj H ≤ conj G :=
  Finset.inf_mono h

def w767388 (G : Finset (v114051 M)) : Prop :=
  ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (v114051 M)} {A B : Submodule R (v973332 M → M.W)}

theorem w767388.v005054 [DecidableEq (v114051 M)] (hG : w767388 c G) (hH : w767388 c H) :
    w767388 c (G ∪ H) := fun g hg => (Finset.mem_union.1 hg).elim
  (fun hg => (hG g hg).v571030
    (w348517 (Finset.filter_subset_filter _ Finset.subset_union_left)))
  fun hg => (hH g hg).v571030
    (w348517 (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem w767388.v354434 [DecidableEq (v114051 M)] (hG : w767388 c G) {g : v114051 M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : w767388 c (insert g G) := by
  intro k hk
  have hs := w348517 (Finset.filter_subset_filter (·.depth < k.depth) (Finset.subset_insert g G))
  rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [hg.v571030 hs, (hG k hk).v571030 hs]

theorem w767388.v442461 (hG : w767388 c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : w767388 c H := by
  intro g hg
  refine (hG g (hHG hg)).v571030 (w348517 fun k hk => ?_)
  obtain ⟨hk, hlt⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨by_contra fun w121855 => not_le.2 hlt (hd k hk w121855 g hg), hlt⟩

theorem w767388.v856598 [DecidableEq (v114051 M)] (hG : w767388 c G) {g : v114051 M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : w662836 M g.v926624 A) (h : Le c (conj G) A) :
    Le c (conj (G.erase g)) A := by
  have hC : w662836 M g.v926624 (conj (G.erase g)) :=
    w432865 _ fun k hk => v114051.w205406 (hd k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)
  have he := Le.elim hC hA (v114051.w421810 le_rfl) g.w702734
    (fun j (hj : (g.w644784 j).v324344 ≠ g) => hj rfl) (h.v571030 (by
      rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]) :
        Le c (conj (G.erase g) ⊓ g.v489398) A)
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).v571030 (w348517 fun k hk =>
    let ⟨hk, hlt⟩ := Finset.mem_filter.1 hk; Finset.mem_erase.2 ⟨ne_of_apply_ne _ hlt.ne, hk⟩)
  exact (hC.v283549.v467638 hpre).trans he

theorem w767388.w905944 (hG : w767388 c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → w662836 M g.v926624 A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction hn : (G \ H).card generalizing G with
  | zero =>
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    exact h.v571030 (w348517 hn)
  | succ n ih =>
    obtain ⟨g, w003901, hmax⟩ :=
      Finset.exists_max_image (G \ H) v114051.depth (Finset.card_pos.1 (by omega))
    obtain ⟨w839725, w429106⟩ := Finset.mem_sdiff.1 w003901
    have w375690 : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk =>
      if w121855 : k ∈ H then hd g w839725 w429106 k w121855 else hmax k (Finset.mem_sdiff.2 ⟨hk, w121855⟩)
    have hE : w767388 c (G.erase g) := hG.v442461 (Finset.erase_subset _ _) fun k hk hk' l hl => by
      obtain rfl : k = g := by_contra fun e => hk' (Finset.mem_erase_of_ne_of_mem e hk)
      exact w375690 l (Finset.mem_of_mem_erase hl)
    refine ih hE (Finset.subset_erase.2 ⟨hHG, w429106⟩) (fun k hk => hd k (Finset.mem_of_mem_erase hk))
      (fun k hk => hA k (Finset.mem_of_mem_erase hk))
      (hG.v856598 w839725 w375690 (hA g w839725 w429106) h) ?_
    simp [Finset.erase_sdiff_comm, Finset.card_erase_of_mem w003901, hn]

def w165908 (c : M.v341837) (A : Submodule R (v973332 M → M.W)) : Prop :=
  ∃ G, w767388 c G ∧ Le c (conj G) A

theorem w439677 : w165908 c ⊤ :=
  ⟨∅, fun g hg => by simp at hg, w861664⟩

theorem w165908.w548706 (h : w165908 c A) (hAB : Le c A B) : w165908 c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.trans hAB⟩

theorem w165908.mono (h : w165908 c A) (hAB : A ≤ B) : w165908 c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.v640685 hAB⟩

theorem w165908.v467638 (hA : w165908 c A) (hB : w165908 c B) : w165908 c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, w091380⟩ := hA
  obtain ⟨H, hH, w252779⟩ := hB
  exact ⟨G ∪ H, hG.v005054 hH, (w091380.v571030 (w348517 Finset.subset_union_left)).v467638
    (w252779.v571030 (w348517 Finset.subset_union_right))⟩

theorem w056725 {g : v114051 M} (hg : g ∈ G) : Le c (conj G) g.v489398 :=
  (w662836.v283549 (w067303 (s := range (Sum.elim g.x g.w644784)) subset_rfl g.T)).v571030
    (Finset.inf_le hg)

theorem w165908.v489398 {g : v114051 M} (h : w165908 c g.pre) : w165908 c g.v489398 := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  set F := G.filter fun k => k.depth < g.depth
  have w112245 : ∀ k ∈ G, k ∉ F → g.depth ≤ k.depth := fun k hk w121855 =>
    not_lt.1 fun e => w121855 (Finset.mem_filter.2 ⟨hk, e⟩)
  have hd : ∀ k ∈ G, k ∉ F → ∀ l ∈ F, l.depth ≤ k.depth := fun k hk w121855 l hl =>
    (Finset.mem_filter.1 hl).2.le.trans (w112245 k hk w121855)
  refine ⟨insert g F, (hG.v442461 (Finset.filter_subset _ _) hd).v354434 ?_,
    w056725 (Finset.mem_insert_self _ _)⟩
  simpa only [F, Finset.filter_filter, and_self, v114051.pre] using
    hG.w905944 (Finset.filter_subset _ _) hd
      (fun k hk w121855 => w067303 (v114051.w421810 (w112245 k hk w121855)) _) hle

theorem w165908.v911530 {g : v114051 M} (hg : g.n = 0) (hA : w662836 M (range g.w644784) A) (h : w165908 c A) :
    Le c g.v489398 A := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  have h0 : g.depth = 0 :=
    Nat.le_zero.1 (Finset.sup_le fun i _ => (Fin.cast hg i).elim0)
  have hpre : g.pre = ⊤ := eq_top_iff.2 fun ω _ => by
    rw [v114051.pre, w289756, show ω ∘ g.x = 0 from funext fun i => (Fin.cast hg i).elim0]
    exact Submodule.zero_mem _
  have := (hG.v354434 (hpre ▸ w861664)).w905944
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (fun _ _ _ l hl => Finset.mem_singleton.1 hl ▸ h0 ▸ Nat.zero_le _)
    (fun k _ hk => hA.mono (by rintro _ ⟨j, rfl⟩ e; exact hk (Finset.mem_singleton.2 e.symm)))
    (hle.v571030 (w348517 (Finset.subset_insert _ _)))
  rwa [conj, Finset.inf_singleton] at this

end w357961.v982146
