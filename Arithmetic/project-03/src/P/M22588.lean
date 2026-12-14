module
public import P.M31977
public import P.M50044
public import P.M43861
public import P.M35475
public import P.M96122

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w574903 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => w524820 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def w549196 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => w541713 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def w736544 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => w565546 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def w701406 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => w645805 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def w579178 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    (Computable fun p : ℕ × ℕ => w506506 (fun n d t => A (n, d, t)) p.1 p.2) ∧
      Computable fun n : ℕ => w616419 (fun n d t => A (n, d, t)) n

def w236272 : Prop :=
  ∀ (A : ℕ × ℕ × ℕ → ℕ) (w809109 : ℕ → ℕ), Computable A → Computable w809109 →
    Computable fun p : ℕ × ℕ × ℕ => w710467 (fun n d t => A (n, d, t)) w809109 p.1 p.2.1 p.2.2

def w973286 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, w518217 A → w864747 A

end w439130.v447140.v804606
