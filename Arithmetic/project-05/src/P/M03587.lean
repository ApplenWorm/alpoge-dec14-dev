module
public import P.M89310
public import P.M62262
public import P.M77528
public import P.M69445

@[expose] public section

namespace w387988.w206840

open w533159

theorem w302599 {M : ℕ} (h : w302087 M) : w345383 := ⟨M, h⟩

theorem w046179 {M : ℕ → ℕ} (h : w727275 M) : w798429 :=
  fun r hr => ⟨M r, h r hr⟩

theorem w872307 {M : ℕ → ℕ} (h : w378613 M) : w215380 :=
  fun r hr => ⟨M r, h r hr⟩

theorem w491683 {M : ℕ → ℕ} (h : w792980 M) : w514921.w775338 :=
  fun r hr => ⟨M r, h r hr⟩

theorem w370806 {M : ℕ → ℕ} (h : w195117 M) :
    w514921.w026973 :=
  fun r => ⟨M r, fun f hf hr => h r f hf hr⟩

theorem w501051 {M : ℕ} (h : w110936 M) :
    w514921.w890436 := ⟨M, h⟩

def w371991 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (w574150 F B → w335246 F) ∧
      (w807983 F B → w612956 F)) ∧
    ∀ B, w738388 B → w642999

def w726862 : Prop :=
  ∀ B, (w246719 B → w857489) ∧ (w189150 B → w018618)

def w167813 : Prop :=
  ∀ B, (w448471 B → w855023) ∧ (w713028 B → w298221)

theorem w255488 {B : ℕ → ℕ} (h : w733564 B) :
    w740339 B :=
  fun g S p hp => (h g S p hp).imp_left fun ⟨Γ, h₁, h₂, _⟩ => ⟨Γ, h₁, h₂⟩

def w059071 : Prop :=
  ∀ B, (w740339 B → w855023) ∧ (w652593 B → w435275) ∧
    (w314192 B → w769957)

def w403757 : Prop :=
  (∀ B, (w302304 B → w561752) ∧ (w719882 B → w163657)) ∧
    ∀ b, w870626 b → w306438

end w387988.w206840
