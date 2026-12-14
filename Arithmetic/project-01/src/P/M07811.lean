import P.M58924
import P.M09240

namespace w595962

open w277889

variable {α : Type} [Primcodable α] {s x y : α → ℕ} {i : ℕ}

private theorem v298554.v818318 (hx : v298554 s i x) : (v298554 s (i + 4) fun a => w543411 (x a)) ∧
    (v298554 s (i + 8) fun a => w742928 (x a)) ∧ v298554 s (i + 14) fun a => w410792 (x a) := by
  unfold w543411 w493923 w410792 w035161 w742928
  refine ⟨?_, ?_, ?_⟩ <;>
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | with_reducible first | apply v298554.add | apply v298554.mul | apply v298554.pow | apply v298554.v038148

private theorem v298554.w563413 (hx : v298554 s i x) (hy : v298554 s i y) :
    v298554 s (i + 20) fun a => w563413 (x a) (y a) := by
  unfold w595962.w563413 w697047
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | with_reducible first | apply v298554.add | apply v298554.mul | apply v298554.pow | apply v298554.v038148

private theorem v298554.w179957 (hx : v298554 s i x) (hy : v298554 s i y) :
    v298554 s (i + 25) fun a => w179957 (x a) (y a) := by
  unfold w595962.w179957 w421983
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact (hx.w563413 hy).mono (by omega)
    | with_reducible first | apply v298554.add | apply v298554.mul | apply v298554.pow

theorem w173613 : v298554 id 4 w543411 := (v298554.v929462 .id fun _ => le_rfl).v818318.1

theorem w452425 : v298554 (fun p : ℕ × ℕ => p.1 + p.2) 42 fun p => w965672 p.1 p.2 := by
  have hx : v298554 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.1 := .v929462 .fst fun _ => le_self_add
  have hy : v298554 (fun p : ℕ × ℕ => p.1 + p.2) 0 fun p => p.2 := .v929462 .snd fun _ => le_add_self
  obtain ⟨-, degree, size⟩ := (hx.w179957 hy).v818318
  unfold w965672 w009558
  generalize w179957 = B, w742928 = u, w410792 = v at degree size ⊢
  repeat' first
    | exact .const (by decide)
    | exact hx.mono (by omega)
    | exact hy.mono (by omega)
    | exact degree.mono (by omega)
    | exact size.mono (by omega)
    | with_reducible first | apply v298554.add | apply v298554.mul | apply v298554.pow | apply v298554.v038148

end w595962
