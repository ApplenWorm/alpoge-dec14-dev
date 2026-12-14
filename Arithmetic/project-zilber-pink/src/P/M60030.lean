import P.M24587
import P.M01299
import P.M19813

set_option autoImplicit false
noncomputable section
namespace w837530.Q.w357100
open Set Pointwise w399838.B.w529675
section
variable {G A : Type} [Group G] [MulAction G A] {Λ Γ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
  {K K' K'' : ℕ → Set A → Prop} {V W y : Set A}
theorem w743330 (q : w297251 Λ T j C C' S S' K K') (v : C' V) (a : w508236 C y) : v522024 C' S' V (w557745 Λ y) ↔ v522024 C S V y :=
  ⟨fun o => ⟨a, w919389.trans o.2.1, fun _ b c d => q.w873941 a ▸ q.w873941 b ▸ o.2.2 _ (q.sbo b) (q.v269580 b a.1 c) ((w689640 d).trans (q.inv v))⟩,
    fun o => ⟨q.sbo a, (w689640 o.2.1).trans (q.inv v), fun Y c d e => by
      obtain ⟨u, u1, rfl⟩ := q.v387518 c
      obtain ⟨t, m, l⟩ := q.w996693 a u1.1 (w919389.trans d.1)
      have s := q.w088739 (q.t t m) u1
      rw [← w207126 (W := u) (q.t t m)] at d e ⊢
      rw [q.w873941 a, q.w873941 s]
      exact o.2.2 _ s ⟨l, fun z => d.2 (w689640 z)⟩ (w919389.trans e)⟩⟩
theorem v224196 (q : w297251 Γ T j C C' S S' K K') (q' : w297251 Λ T' j' C C'' S S'' K K'') (l : Λ ≤ Γ) (v : C' V) :
    C'' V ∧ ∀ W, v522024 C' S' V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, v522024 C'' S'' V W₀) ∧ W = Set.sUnion 𝒲 := by
  have m : ∀ Y : Set A, w557745 Λ Y ⊆ w557745 Γ Y := fun _ _ ⟨γ, g, z⟩ => ⟨γ, l g, z⟩
  have v' : C'' V := ((m V).trans (q.inv v)).antisymm w919389 ▸ q'.co (q.v337716 v)
  refine ⟨v', fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := q.v387518 o.1
  refine ⟨(fun γ => w557745 Λ (γ • y)) '' (Γ : Set G), ?_, Subset.antisymm ?_ (sUnion_subset ?_)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (w743330 q' v' (q.w088739 g a)).2 ((w743330 q v (q.w088739 g a)).1 ((w207126 (W := y) g).symm ▸ o))
  · rintro _ ⟨γ, g, x, b, rfl⟩
    exact ⟨_, ⟨γ, g, rfl⟩, w919389 (smul_mem_smul_set b)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (m _).trans_eq (w207126 g)
end
open w581521 w175273 w175273.w363439 w837530.v795985
open v805736.w446365 (w253824 w152397 w221617 w161232 w338638)

theorem w625813 (aut : w175273.w781405) (sp : w998125) (w685942 : w999437) {n : ℕ} {D : w194980 n} {μ₀} (p : μ₀ ∈ w175273.w715738 D) {Λ Γ V} (l : Λ ≤ Γ)
    (a : w175273.v724242 D μ₀ Λ) (b : w175273.v724242 D μ₀ Γ) (v : w228282.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ) V) :
    w228282.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Λ) V ∧ ∀ W, w348806 D μ₀ Γ V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, w348806 D μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲 := by
  have c : v071449.w632472 D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => w738394.w136555 aut p, fun _ _ _ => w738394.w298229 aut p⟩
  have i : ∀ {Γ}, w175273.v724242 D μ₀ Γ → ∃ i, v185394 D μ₀ Γ i := fun ⟨x, T, f, t⟩ =>
    ⟨_, x, f.toFinset, le_rfl, fun γ g => (t γ g).imp fun _ z => ⟨f.mem_toFinset.2 z.1, z.2⟩⟩
  obtain ⟨N, n1, w570428, w074350⟩ := (aut _ D μ₀ p).2.2 Γ Λ b a
  obtain ⟨_, i0⟩ := i w570428
  obtain ⟨_, w674330⟩ := i b
  obtain ⟨_, w399631⟩ := i a
  obtain ⟨P, -, u⟩ := w020806 c w074350 aut sp w685942 p i0 w674330 (n1.trans inf_le_left)
  obtain ⟨Q, -, q⟩ := w020806 c w074350 aut sp w685942 p i0 w399631 (n1.trans inf_le_right)
  let := w845128 n
  exact v224196 u q l v

theorem opt (a : w481439) (w318025 : w262357) (w925231 : w006228) (l1 : w436873) (emb : w420961) (w377185 : w390190) (w244467 : w442062) (aut : w175273.w781405) (w603763 : w594480) (grp : w993993)
    (w131841 : w549248) (w095070 : w772392) (w573453 : w998125) (mod : w282578) (alg : w809032) (w914363 : w918180) : w797695 := fun n D μ₀ p Λ' Γ V le a'' a' v => by
  have c := v071449.w040329 w244467 aut p
  have n1 := a.G.f.w398042
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := w283628 a w318025 w925231 l1 emb w377185 w603763 grp w131841 w095070 mod alg w914363 p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := v568754.v738330 aut w603763 p a₀ b (l.trans inf_le_right) nm
  have c₁' := v568754.v738330 aut w603763 p a' b (l.trans inf_le_left) nm
  have c₀ := v568754.v738330 (D := D.v906890) aut w603763 p a₀ b (l.trans inf_le_right) nm
  have w870404 := v568754.v738330 (D := D.v906890) aut w603763 p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.w318652 n₁.wf n₁.bdd
  have w737203 := c₀.w318652 n₀.wf n₀.bdd
  have st := c.w465068 a'
  have op : ∀ W, w348806 D μ₀ Γ V W → w348806 D.v906890 μ₀ Γ V W := fun W o => w193118 (X := w175273.v202846 D μ₀) (𝓕 := w175273.w382262 D.v906890 μ₀ Γ)
    (𝓖 := w175273.w382262 D μ₀ Γ) (w467740 := w175273.w733592 D.v906890 μ₀ Γ) (w599178 := w175273.w733592 D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => w635750 c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := w338638 c₁'.cl n1 o₁ c₁'.act c₁'.w590779 w
      have w253539 := w635750 c b y
      exact ⟨(w152397 w870404.cl n1 w737203 w870404.act w870404.w590779 w253539).trans ((w152397 c₀.cl n1 w737203 c₀.act c₀.w590779 w253539).symm.trans
        ((du _ (c₁.v121055 y).1 (c₀.v121055 w253539)).trans (congrArg (· + k) ((w152397 c₁.cl n1 o₁ c₁.act c₁.w590779 y).trans
          (w152397 c₁'.cl n1 o₁ c₁'.act c₁'.w590779 y).symm)))), w737203.bdd.mono ((w221617 w870404.cl n1 w737203 w870404.act w870404.w590779
            (v805736.w446365.w182079 w870404.act (w253824 y.1)).subset).subset.trans (w161232 (w253824 w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, w504903.ge (mem_connectedComponentIn p)⟩, by
      rw [w504903, ((st (w175273.v202846 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨w770869 aut p s, w573453 _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => w416887 aut p a' s (v568754.w004102 ((st W).1 w.1).2) m (w253824 w.1 m) l) v o
  have h := w625813 aut w573453 (w852706 a.b.w866508 w925231 emb grp w095070 aut w603763) (D := D.v906890) p le a'' a' ((st V).1 v).1
  exact ⟨h.1, fun W o => h.2 W (op W o)⟩

end w837530.Q.w357100
