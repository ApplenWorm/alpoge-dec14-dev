import P.M31213

set_option autoImplicit false
namespace w228282
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (w060384 : Set A → Prop)

def w361060 : Prop := ∀ V, w989219 X 𝓕 V → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, w060384 Q ∧ Q ⊆ V) ∧
  ∀ S, w060384 S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q
def w716924 : Prop := ∀ V S, w989219 X 𝓕 V → IsLeast {S | w060384 S ∧ V ⊆ S} S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
  (∀ Q ∈ 𝒬, w989219 X 𝓕 Q ∧ Q ⊂ V) ∧ ∀ T, w060384 T → dim X 𝓕 T + dim X 𝓕 V < dim X 𝓕 S → V ∩ T ⊆ ⋃₀ 𝒬

variable {X 𝓕 w060384} {R : A → A → Prop} {N : ℕ}
theorem v556251.v121055 {W : Set A} (h : v556251 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem w423299 (hb : IsGreatest (v043199 X 𝓕 X) N) (W : Set A) : N ∈ upperBounds (v043199 X 𝓕 W) :=
  fun _ ⟨c, a, b⟩ => hb.2 ⟨c, a, fun i => ⟨(b i).1, (b i).1.1.v121055⟩⟩
theorem w554663 (hb : IsGreatest (v043199 X 𝓕 X) N) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le' fun _ ⟨c, a, b⟩ => le_csSup ⟨N, w423299 hb W'⟩ ⟨c, a, fun i => ⟨(b i).1, (b i).2.trans h⟩⟩
theorem w487861 (hb : IsGreatest (v043199 X 𝓕 X) N) {W W' : Set A} (hW : w989219 X 𝓕 W) (hW' : w989219 X 𝓕 W')
    (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' := by
  obtain ⟨c, a, b⟩ : dim X 𝓕 W ∈ v043199 X 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, fun i j e => absurd e (by omega), fun _ => ⟨hW, subset_rfl⟩⟩ ⟨N, w423299 hb W⟩
  refine le_csSup ⟨N, w423299 hb W'⟩ ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using (b _).2.trans_ssubset h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact a i.castSucc_lt_succ
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hW'
    · simpa using ⟨(b i).1, (b i).2.trans h.subset⟩
theorem w090872 (hb : IsGreatest (v043199 X 𝓕 X) N) {W S : Set A} (h : IsLeast {S | w060384 S ∧ W ⊆ S} S) :
    w316019 X 𝓕 w060384 W = dim X 𝓕 S - dim X 𝓕 W := by
  have : IsLeast {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} (dim X 𝓕 S) :=
    ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun n ⟨T, a, b, c⟩ => c ▸ w554663 hb (h.2 ⟨a, b⟩)⟩
  rw [w316019, this.csInf_eq]
theorem w099934 (hb : IsGreatest (v043199 X 𝓕 X) N) {V P : Set A} (hP : w989219 X 𝓕 P) (h : P ⊆ V) :
    ∃ W, w061664 X 𝓕 w060384 V W ∧ P ⊆ W ∧ w316019 X 𝓕 w060384 W ≤ w316019 X 𝓕 w060384 P := by
  have w236842 : BddAbove (dim X 𝓕 '' {W | w989219 X 𝓕 W ∧ W ⊆ V ∧ P ⊆ W ∧ w316019 X 𝓕 w060384 W ≤ w316019 X 𝓕 w060384 P}) :=
    ⟨N, by rintro _ ⟨W, -, rfl⟩; exact csSup_le' (w423299 hb W)⟩
  obtain ⟨W, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨P, by exact ⟨hP, h, subset_rfl, le_rfl⟩⟩) w236842
  refine ⟨W, ⟨a, b, fun W' x y z => not_le.1 fun hn => ?_⟩, c, d⟩
  exact absurd (le_csSup w236842 ⟨W', ⟨x, z, c.trans y.subset, hn.trans d⟩, rfl⟩) (e ▸ not_le.2 (w487861 hb a x y))

theorem w924622.w364572 (h : w924622 X 𝓕 w060384 R N) : w361060 X 𝓕 w060384 := by
  obtain ⟨⟨-, -, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V hV => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | w061664 X 𝓕 w060384 V W ∧ w060384 W} ⊆ _),
    fun Q a => ⟨a.2, a.1.2.1⟩, fun S a b => ?_⟩
  obtain ⟨W, w247127, w187560, w850106⟩ := w099934 (w060384 := w060384) hb (h1 S a) b
  obtain ⟨T, hT⟩ := h2 W w247127.1
  rw [w090872 hb hT, w090872 hb (S := S) ⟨⟨a, subset_rfl⟩, fun _ x => x.2⟩] at w850106
  refine ⟨W, ⟨w247127, ?_⟩, w187560⟩
  by_cases e : W = T
  · exact e ▸ hT.1.1
  · have := w487861 hb w247127.1 (h1 T hT.1.1) (hT.1.2.ssubset_of_ne e)
    omega
theorem w924622.w227120 (h : w924622 X 𝓕 w060384 R N) (hR : ∀ p ∈ X, R p p) : w716924 X 𝓕 w060384 := by
  obtain ⟨⟨h0, hc, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V S hV hS => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | w061664 X 𝓕 w060384 V W ∧ W ≠ V} ⊆ _),
    fun Q a => ⟨a.1.1, a.1.2.1.ssubset_of_ne a.2⟩, fun T a b p hp => ?_⟩
  have sub : ∀ W, v556251 X 𝓕 W → p ∈ W → v954721 R {p} ⊆ W := fun W x y q ⟨p', w617143, w020316⟩ => hc W x ▸ ⟨p', w617143 ▸ y, w020316⟩
  have hP := h0 p (hV.1.v121055 hp.1)
  obtain ⟨W, w247127, w187560, w850106⟩ := w099934 (w060384 := w060384) hb hP (sub V hV.1 hp.1)
  obtain ⟨T', hT⟩ := h2 _ hP
  have := w554663 hb (hT.2 ⟨a, sub T (h1 T a).1 hp.2⟩)
  refine ⟨W, ⟨w247127, fun e => ?_⟩, w187560 ⟨p, rfl, hR p (hV.1.v121055 hp.1)⟩⟩
  rw [e, w090872 hb hS, w090872 hb hT] at w850106
  omega
end w228282
