import Mathlib

def wishpool_target_prop : Prop :=
  let isPermutation (word : List ℕ) : Prop :=
    word.Nodup ∧ ∀ value ∈ word, value < word.length
  let contains (pat word : List ℕ) : Prop :=
    ∃ positions : Fin pat.length → Fin word.length,
      StrictMono positions ∧
        ∀ i j : Fin pat.length,
          (pat.get i < pat.get j ↔ word.get (positions i) < word.get (positions j))
  let avoids (basis : Finset (List ℕ)) (word : List ℕ) : Prop :=
    ∀ pat ∈ basis, ¬ contains pat word
  let State := List ℕ × List ℕ × List ℕ
  let step (basis : Finset (List ℕ)) (s : ℕ) (state next : State) : Prop :=
    avoids basis next.2.1 ∧
      ((∃ (value : ℕ) (input front back output : List ℕ),
          state = (value :: input, front ++ back, output) ∧
          next = (input, front ++ (value :: back), output)) ∨
       (∃ (value : ℕ) (input front back output : List ℕ),
          state = (input, front ++ (value :: back), output) ∧
          front.length < s ∧
          next = (input, front ++ back, output ++ [value])) ∨
       (∃ (value : ℕ) (input container output : List ℕ),
          state = (value :: input, container, output) ∧
          next = (input, container, output ++ [value])))
  let generates (basis : Finset (List ℕ)) (s : ℕ) (output : List ℕ) : Prop :=
    avoids basis [] ∧
      Relation.ReflTransGen (step basis s)
        (List.range output.length, [], []) ([], [], output)
  ∀ (basis : Finset (List ℕ)), (∀ pat ∈ basis, isPermutation pat) →
    ∀ (s : ℕ), 0 < s →
      ∃ outputBasis : Finset (List ℕ),
        (∀ pat ∈ outputBasis, isPermutation pat) ∧
          ∀ output : List ℕ, isPermutation output →
            (generates basis s output ↔ avoids outputBasis output)
