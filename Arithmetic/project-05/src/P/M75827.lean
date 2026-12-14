module
public import P.M93893

@[expose] public section

namespace w387988.w206840

open NumberField w439130.V.w618655

variable {B B' : ℕ → ℕ} {b b' : ℕ}

theorem w302087.mono (h : w302087 b) (hb : b ≤ b') : w302087 b' :=
  fun M hM => h M (hb.trans hM)

theorem w727275.mono (h : w727275 B) (hB : ∀ g, B g ≤ B' g) :
    w727275 B' :=
  fun r hr f h₁ h₂ h₃ h₄ => h r hr f h₁ h₂ h₃ fun i hi => h₄ i (hi.trans_le (hB r))

theorem w378613.mono (h : w378613 B) (hB : ∀ g, B g ≤ B' g) :
    w378613 B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem w792980.mono (h : w792980 B) (hB : ∀ g, B g ≤ B' g) : w792980 B' :=
  fun r hr f h₁ h₂ h₃ => h r hr f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem w195117.mono (h : w195117 B) (hB : ∀ g, B g ≤ B' g) :
    w195117 B' :=
  fun r f h₁ h₂ h₃ => h r f h₁ h₂ fun i hi => h₃ i (hi.trans_le (hB r))

theorem w110936.mono (h : w110936 b) (hb : b ≤ b') :
    w110936 b' :=
  fun g h₁ h₂ a c hc h₃ => h g h₁ h₂ a c hc fun i hi => h₃ i (hi.trans_le hb)

section Field

variable {F : Type} [Field F] [NumberField F] {g : ℕ}

theorem w927215.mono (h : w927215 F g b) (hb : b ≤ b') : w927215 F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem w509006.mono (h : w509006 F g b) (hb : b ≤ b') :
    w509006 F g b' :=
  fun d f α β h₁ h₂ h₃ h₄ h₅ h₆ n hn => h d f α β h₁ h₂ h₃ h₄ h₅ h₆ n (hb.trans hn)

theorem w574150.mono (h : w574150 F B) (hB : ∀ g, B g ≤ B' g) :
    w574150 F B' := fun g hg => (h g hg).mono (hB g)

theorem w807983.mono (h : w807983 F B)
    (hB : ∀ g, B g ≤ B' g) : w807983 F B' := fun g hg => (h g hg).mono (hB g)

end Field

theorem w031147.mono (h : w031147 B)
    (hB : ∀ g, B g ≤ B' g) : w031147 B' :=
  fun g F _ _ hF => ⟨(h g F hF).1.mono (hB g), (h g F hF).2.mono (hB g)⟩

theorem w738388.mono (h : w738388 B)
    (hB : ∀ g, B g ≤ B' g) : w738388 B' :=
  fun g f α h₁ h₂ h₃ h₄ n hn => h g f α h₁ h₂ h₃ h₄ n ((hB g).trans hn)

theorem w166672.mono {α : Type} [PseudoMetricSpace α] {n : ℕ} {T : Set α} {p : Fin n → α}
    (h : w166672 b T p) (hb : b ≤ b') : w166672 b' T p :=
  fun z hz i => (h z hz i).mono hb

theorem w246719.mono (h : w246719 B) (hB : ∀ g, B g ≤ B' g) : w246719 B' :=
  fun g S hS a b c hab u w h₁ h₂ h₃ h₄ => (h g S hS a b c hab u w h₁ h₂ h₃ h₄).mono (hB g)

theorem w189150.mono (h : w189150 B) (hB : ∀ g, B g ≤ B' g) :
    w189150 B' :=
  fun g S hS c r hr u w h₁ h₂ h₃ h₄ => (h g S hS c r hr u w h₁ h₂ h₃ h₄).mono (hB g)

theorem w314192.mono (h : w314192 B) (hB : ∀ g, B g ≤ B' g) :
    w314192 B' :=
  fun g S p hp => (h g S p hp).imp (·.mono (hB g))
    fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩

theorem w740339.mono (h : w740339 B) (hB : ∀ g, B g ≤ B' g) :
    w740339 B' := fun g S p hp => (h g S p hp).imp_right (·.mono (hB g))

theorem w733564.mono (h : w733564 B) (hB : ∀ g, B g ≤ B' g) :
    w733564 B' :=
  fun g S p hp => (h g S p hp).imp (fun ⟨Γ, h₁, h₂, h₃⟩ => ⟨Γ, h₁, h₂, h₃.mono (hB g)⟩)
    (·.mono (hB g))

theorem w448471.mono (h : w448471 B) (hB : ∀ g, B g ≤ B' g) :
    w448471 B' :=
  fun g S p hp => (h g S p hp).imp_right (·.trans (by exact_mod_cast hB g))

theorem w713028.mono (h : w713028 B) (hB : ∀ g, B g ≤ B' g) :
    w713028 B' :=
  fun g S p hp => (h g S p hp).imp fun _ hP => ⟨hP.1, hP.2.1.trans (hB g), hP.2.2⟩

theorem w652593.mono (h : w652593 B) (hB : ∀ g, B g ≤ B' g) :
    w652593 B' := by
  intro g S p hp x ρ hρ
  obtain ⟨y, hy⟩ := h g S p hp x ρ hρ
  refine ⟨y, (Metric.ball_subset_ball ?_).trans hy⟩
  gcongr
  exact hB g

theorem w302304.mono (h : w302304 B) (hB : ∀ g, B g ≤ B' g) :
    w302304 B' :=
  fun g P h₁ h₂ x y h₃ => w211533 (h g P h₁ h₂ x y h₃) (hB g)

theorem w719882.mono (h : w719882 B) (hB : ∀ g, B g ≤ B' g) :
    w719882 B' :=
  fun g P h₁ h₂ h₃ x y h₄ => w211533 (h g P h₁ h₂ h₃ x y h₄) (hB g)

theorem w870626.mono (h : w870626 b) (hb : b ≤ b') :
    w870626 b' :=
  fun x y h₁ h₂ h₃ h₄ => w211533 (h x y h₁ h₂ h₃ h₄) hb

theorem w146709 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.2 :=
  (hK.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    (Computable.snd.comp (Computable.snd.comp Computable.snd))))).of_eq fun _ => rfl

theorem w145256 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2 + K p.1 p.2.1 p.2.2.2 :=
  Primrec.nat_add.to_comp.comp hA (w146709 hK)

theorem w733135 {C : ℕ → ℕ → ℕ} (hB : Computable B) (hC : Computable₂ C) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => B p.1 + C p.1 p.2.2.1 :=
  Primrec.nat_add.to_comp.comp (hB.comp Computable.fst)
    (hC.comp Computable.fst (Computable.fst.comp (Computable.snd.comp Computable.snd)))

end w387988.w206840
