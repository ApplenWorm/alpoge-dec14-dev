import P.M74800
import P.M95721
import P.M43299

set_option autoImplicit false
noncomputable section
namespace w837530.v795985
open w581521 w175273 Set
open v805736.w446365 (w253824 w152397 w221617 w161232 w338638)

theorem v609327 (a : w481439) (w318025 : w262357) (w925231 : w006228) (l1 : w436873) (emb : w420961) (w377185 : w390190) (w244467 : w442062) (aut : w175273.w781405) (w603763 : w594480) (grp : w993993)
    (w131841 : w549248) (w095070 : w772392) (w573453 : w998125) (mod : w282578) (alg : w809032) (w914363 : w918180) : w404137 := fun n D μ₀ p Γ C a' h V v => by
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
  have w543558 : V ⊆ w175273.v202846 D μ₀ := w253824 (𝓕 := w175273.w382262 D μ₀ Γ) v
  obtain ⟨v0, v1⟩ := (st V).1 v
  obtain ⟨⟨δ, h1⟩, h2⟩ := h V v0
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
  refine ⟨⟨δ, (w644938 (D := D) (μ₀ := μ₀)).antisymm (w443204 w543558 (v568754.w004102 v1) subset_rfl) ▸ w402700 c h1⟩, fun δ t => ?_⟩
  obtain ⟨f1, f2, w207706⟩ := h2 δ (w641216 t)
  refine ⟨f1.subset op, (Set.ncard_le_ncard op f1).trans f2, fun W o => ?_⟩
  obtain ⟨Z, w617143, w020316⟩ := w207706 W (op W o)
  exact ⟨_, w402700 c w617143, ⟨o.1, w443204 (o.2.1.trans w543558) (v568754.w004102 ((st W).1 o.1.1).2) w020316.1.2⟩,
    fun Y y l => w020316.2 ⟨w635750 c a' y.1, y.2.trans w644938⟩ l⟩

end w837530.v795985
