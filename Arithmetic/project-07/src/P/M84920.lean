module

public import P.M36468
public import P.M88508

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section

lemma w207688 {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) {j : J} {p : P} (h : ν j = p) :
    w043798 (fun _ => 1) ν v p = v j := by
  subst h
  simp only [w043798, true_and, hν.eq_iff]
  exact w967944 j v
lemma w966214 {J P : Type} [Fintype J] {ν : J → P} (v : J → F) {p : P} (h : ¬ ∃ j, ν j = p) :
    w043798 (fun _ => 1) ν v p = 0 :=
  sum_eq_zero fun j _ => by rw [w689352 fun e => h ⟨j, e.2⟩, zero_mul]

namespace w412838
variable (𝓛 : w412838)
abbrev w102596 := 𝓛.w376745 ⊕ Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685
abbrev v834915 := (Fin (𝓛.H + 1) × 𝓛.w464435) × (𝓛.w046264 ⊕ 𝓛.w812906 × Option 𝓛.w613442) ⊕ 𝓛.w102596 × Option (Fin 𝓛.b)
abbrev w470272 := Option (Fin 𝓛.b) ⊕ 𝓛.w613442
abbrev w080086 := (𝓛.w376745 ⊕ Fin 𝓛.w392597) × 𝓛.w470272

def w246041 (rw : 𝓛.v834915 → F) (ad : v188849 𝓛.T) (u : 𝓛.w102596) : 𝓛.w470272 → F :=
  Sum.elim (fun o => rw (.inr (u, o))) (𝓛.v775217 (ad, u))
def w296168 (c : Fin (𝓛.H + 1)) (rw : 𝓛.v834915 → F) (s : 𝓛.w464435 × 𝓛.w812906) : 𝓛.w470272 → F :=
  Sum.elim (fun o => o.elim (rw (.inl ((c, s.1), .inr (s.2, none)))) (w687516 𝓛.b c))
    fun k => rw (.inl ((c, s.1), .inr (s.2, some k)))
def w246720 (c : Fin (𝓛.H + 1)) (rw : 𝓛.v834915 → F) (ad : v188849 𝓛.T) (ar : 𝓛.w080086 → F) : 𝓛.w779882 → 𝓛.w470272 → F :=
  Sum.elim (𝓛.w296168 c rw) (Sum.elim (fun q k => ar (.inl (c, q), k))
    (Sum.elim (fun r k => ar (.inr r, k)) fun u => 𝓛.w246041 rw ad (.inr u)))
def w696799 (c : Fin (𝓛.H + 1)) (d : 𝓛.w470272 → F) : Prop := d (.inl none) = 1 ∧ (fun t => d (.inl (some t))) = w687516 𝓛.b c
def w891620 (c : Fin (𝓛.H + 1)) (d : 𝓛.w470272 → F) (n : Option 𝓛.w536022) : Prop :=
  (𝓛.w696799 c d ↔ n ≠ none) ∧ ∀ m, n = some m → ∀ k, d (.inr k) = 𝓛.v775217 m k
def v414273 (c : Fin (𝓛.H + 1)) (rw : 𝓛.v834915 → F) (d : 𝓛.w779882 → 𝓛.w470272 → F) (y : 𝓛.w189078 → F) : 𝓛.w189078 → F :=
  Sum.elim (fun k => rw (.inl ((c, k.1), .inl k.2))) fun k => k.2.elim
    (fun a => cond a (v777704 (𝓛.w696799 c (d k.1))) (v777704 k.1.isLeft * y (.inr (k.1, .inl true))))
    fun t => y (.inr (k.1, .inl true)) * d k.1 (.inr t)
end w412838

namespace w308973
variable {𝓛 : w412838} (p : w308973 𝓛)

def v923275 (g : v188849 𝓛.T) (k : 𝓛.w080086) : F :=
  w043798 (fun _ => 1) (𝓛.ψ p.v233583) (fun o => 𝓛.w246041 (p.v970709 o.1) o.1 (.inl o.2) k.2) (g, k.1)

lemma w188904 {c : Fin (𝓛.H + 1)} {g : v188849 𝓛.T} {d : 𝓛.w779882 → 𝓛.w470272 → F}
    (h : ∀ i, 𝓛.w891620 c (d i) (p.v672741 c g i)) (y : 𝓛.w189078 → F) :
    (∀ k, y k = 𝓛.v414273 c (p.v970709 g) d y k) ↔ ∀ k, y k = p.w556193 c g k := by
  have act : ∀ i, (v777704 (𝓛.w696799 c (d i)) : F) = p.w556193 c g (.inr (i, .inl true)) := fun i =>
    w279204 (by simp [(h i).1])
  have key : (∀ i, y (.inr (i, .inl true)) = p.w556193 c g (.inr (i, .inl true))) →
      ∀ k, 𝓛.v414273 c (p.v970709 g) d y k = p.w556193 c g k := by
    rintro e (k | ⟨i, (_ | _) | t⟩)
    · rfl
    · simp [w412838.v414273, e, w556193, w123454, and_comm]
    · exact act i
    · simp only [w412838.v414273, e, w556193, Sum.elim_inr, Sum.elim_inl]
      rcases hi : p.v672741 c g i with _ | m
      · simp
      · simp [(h i).2 m hi]
  exact ⟨fun H k => (H k).trans (key (fun i => (H _).trans (act i)) k),
    fun H k => (H k).trans (key (fun i => H _) k).symm⟩

variable (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
include hb

lemma w520697 (c : Fin (𝓛.H + 1)) : w733006 (w687516 𝓛.b c) = c := w042790 (c.2.trans_le hb)

lemma w520073 (c : Fin (𝓛.H + 1)) (g : v188849 𝓛.T) (u : 𝓛.w102596) :
    𝓛.w696799 c (𝓛.w246041 (p.v970709 g) g u) ↔ p.w049990 (g, u) = some c := by
  simp only [w412838.w696799, w412838.w246041, v970709, Sum.elim_inl, Sum.elim_inr]
  rcases p.w049990 (g, u) with _ | c'
  · simp
  · simp only [Option.elim_some, Option.elim_none, true_and, Option.some.injEq]
    refine ⟨fun e => Fin.ext ?_, fun e => e ▸ rfl⟩
    rw [← w520697 hb c, ← w520697 hb c']; exact congrArg w733006 e

variable {p} (ok : p.v364617)
include ok

omit hb in
lemma w814053 (g : v188849 𝓛.T) (q : 𝓛.w376745) (t : Fin 𝓛.b) : p.v970709 g (.inr (.inl q, some t)) = p.v233583 (g, q) t := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 g q)
  simp [v970709, v233583, e]

lemma w550579 (o : v188849 𝓛.T × 𝓛.w376745) (c : Fin (𝓛.H + 1)) : w733006 (p.v233583 o) = c ↔ p.w049990 (o.1, .inl o.2) = some c := by
  obtain ⟨c', e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  simp [v233583, e, w520697 hb, Fin.ext_iff]
lemma w977340 (c : Fin (𝓛.H + 1)) : #{o | w733006 (p.v233583 o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  simpa only [w550579 hb ok] using ok.2.2.2.2 c
lemma w424572 (o : v188849 𝓛.T × 𝓛.w376745) : w733006 (p.v233583 o) < 𝓛.H + 1 := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (ok.2.1 o.1 o.2)
  rw [(w550579 hb ok o c).2 e]; exact c.2

variable (hψ : 𝓛.w473265)
include hψ

lemma w513225 (c : Fin (𝓛.H + 1)) (g : v188849 𝓛.T) (a : 𝓛.w376745 ⊕ Fin 𝓛.w392597) {S : v188849 𝓛.T × 𝓛.w376745 → Prop}
    {_ : Decidable (∃ o, S o)} (hS : ∀ o, S o ↔ 𝓛.ψ p.v233583 o = (g, a) ∧ p.w049990 (o.1, .inl o.2) = some c) :
    𝓛.w891620 c (fun k => p.v923275 g (a, k))
      (if h : ∃ o, S o then some (h.choose.1, .inl h.choose.2) else none) := by
  have inj := (hψ p.v233583 (w977340 hb ok) (w424572 hb ok)).1
  have w571671 : ∀ o, 𝓛.ψ p.v233583 o = (g, a) → (fun k => p.v923275 g (a, k)) = 𝓛.w246041 (p.v970709 o.1) o.1 (.inl o.2) :=
    fun o e => funext fun k => w207688 inj _ e
  split_ifs with h
  · obtain ⟨e, e'⟩ := (hS _).1 h.choose_spec
    rw [w571671 _ e]
    refine ⟨by simpa using (p.w520073 hb ..).2 e', ?_⟩
    rintro _ ⟨⟩ k; rfl
  · refine ⟨⟨fun a' => ?_, fun e => absurd rfl e⟩, nofun⟩
    by_cases h' : ∃ o, 𝓛.ψ p.v233583 o = (g, a)
    · obtain ⟨o, e⟩ := h'
      rw [w571671 o e] at a'
      exact absurd ⟨o, (hS o).2 ⟨e, (p.w520073 hb ..).1 a'⟩⟩ h
    · exact absurd ((w966214 _ h').symm.trans a'.1) zero_ne_one

lemma w408028 (c : Fin (𝓛.H + 1)) (g : v188849 𝓛.T) (i : 𝓛.w779882) :
    𝓛.w891620 c (𝓛.w246720 c (p.v970709 g) g (p.v923275 g) i) (p.v672741 c g i) := by
  rcases i with s | q | r | u
  · simp only [w412838.w891620, w412838.w696799, w412838.w246720, w412838.w296168, v970709, v672741, Sum.elim_inl, Sum.elim_inr]
    rcases p.src (g, c, s.1) s.2 with _ | n <;> simp
  · simp only [w412838.w246720, v672741, Sum.elim_inr, Sum.elim_inl]
    exact w513225 hb ok hψ c g (.inl (c, q)) fun o => ⟨fun e => ⟨e, (w550579 hb ok o c).1
      ((hψ p.v233583 (w977340 hb ok) (w424572 hb ok)).2 o g _ e)⟩, And.left⟩
  · simp only [w412838.w246720, v672741, Sum.elim_inr, Sum.elim_inl]
    exact w513225 hb ok hψ c g (.inr r) fun o => Iff.rfl
  · simp only [w412838.w891620, w412838.w246720, v672741, Sum.elim_inr, p.w520073 hb]
    split_ifs with e
    · refine ⟨by simp [e], ?_⟩
      rintro _ ⟨⟩ k; rfl
    · simp [e]
end w308973

end
end w357961.v810778
