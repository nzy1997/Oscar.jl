# We implement the SubModuleOfFreeModule-level of the module functionality 
# interface for modules over Laurent polynomial rings.
#
# The approach is to use the representation of Laurent polynomial rings as 
# quotient rings via _polyringquo, and then leverage the existing quotient 
# ring module machinery.

import AbstractAlgebra.Generic: LaurentMPolyWrapRing, LaurentMPolyWrap
import AbstractAlgebra: LaurentMPolyRing, LaurentMPolyRingElem

########################################################################
# The essential functions for membership and coordinates:             #
########################################################################

function Base.in(a::FreeModElem{T}, M::SubModuleOfFreeModule{T}) where {T<:LaurentMPolyRingElem}
  iszero(a) && return true
  a in gens(M) && return true
  return _lifting_map(parent(a))(a) in _quo_module(M)
end

function coordinates(
    v::FreeModElem{T}, 
    M::SubModuleOfFreeModule{T}
  ) where {T<:LaurentMPolyRingElem}
  R = base_ring(M)
  iszero(v) && return sparse_row(R)
  w = _lifting_map(parent(v))(v)
  MQ = _quo_module(M)
  c = coordinates(w, MQ)
  entries = [(i, _from_quo(R, a)) for (i, a) in c if i <= ngens(M)]
  return sparse_row(R, entries)
end

function coordinates(
    v::FreeModElem{T}, 
    M::SubModuleOfFreeModule{T}, 
    task::Symbol
  ) where {T<:LaurentMPolyRingElem}
  return coordinates(v, M)
end

########################################################################
# Kernel computation for Laurent polynomial ring modules               #
########################################################################

@attr Any function kernel(
    f::FreeModuleHom{DomainType, CodomainType}
  ) where {
           DomainType<:FreeMod{<:LaurentMPolyRingElem},
           CodomainType<:FreeMod{<:LaurentMPolyRingElem}
          }
  R = base_ring(codomain(f))
  FQ = _quo_module(domain(f))
  MQ = _as_quo_module(codomain(f))
  id = _iso_with_quo_module(codomain(f))
  phi = _lifting_iso(codomain(f))
  g = hom(FQ, MQ, phi.(f.(gens(domain(f)))))
  K, inc = kernel(g)
  tr = compose(inc, _quo_module_restriction(domain(f)))
  KK, inc2 = sub(domain(f), unique!(filter!(!iszero, elem_type(domain(f))[tr(x) for x in gens(K)])))
  return KK, inc2
end

########################################################################
# Auxiliary helper functions                                           #
########################################################################

# Convert quotient ring element back to Laurent polynomial ring element
function _from_quo(R::LaurentMPolyRing, q::MPolyQuoRingElem)
  backend = _polyringquo(R)
  return preimage(backend, q)
end

# Convert Laurent polynomial ring element to quotient ring element
function _to_quo(R::LaurentMPolyRing, p::LaurentMPolyRingElem)
  backend = _polyringquo(R)
  return image(backend, p)
end

### For a free module F = R^r over Laurent polynomial ring R, this returns 
# the corresponding free module over the quotient ring representation.
@attr FreeMod function _quo_module(F::FreeMod{<:LaurentMPolyRingElem})
  R = base_ring(F)
  backend = _polyringquo(R)
  Q = codomain(backend)
  r = rank(F)
  FQ = FreeMod(Q, r)
  return FQ
end

### Return the canonical map FQ -> F from the Q-module FQ to the R-module F.
@attr FreeModuleHom function _quo_module_restriction(F::FreeMod{T}) where {T<:LaurentMPolyRingElem}
  R = base_ring(F)
  backend = _polyringquo(R)
  Q = codomain(backend)
  FQ = _quo_module(F)
  return hom(FQ, F, gens(F), MapFromFunc(Q, R, x -> preimage(backend, x)))
end

### For a free module F = R^r over Laurent polynomial ring R, this returns a lifting map 
# to the module Q^r over the quotient ring representation.
@attr Any function _lifting_map(F::FreeMod{T}) where {T<:LaurentMPolyRingElem}
  R = base_ring(F)
  backend = _polyringquo(R)
  FQ = _quo_module(F)
  function my_lift(v::FreeModElem{T}) where {T<:LaurentMPolyRingElem}
    parent(v) === F || error("element does not have the right parent")
    w = [image(backend, a)*FQ[i] for (i, a) in coordinates(v)]
    iszero(length(w)) && return zero(FQ)
    return sum(w)
  end
  return my_lift
end

### Return the same module, but as a SubquoModule over the quotient ring
@attr SubquoModule function _as_quo_module(F::FreeMod{T}) where {T<:LaurentMPolyRingElem}
  R = base_ring(F)
  backend = _polyringquo(R)
  Q = codomain(backend)
  FQ = FreeMod(Q, rank(F))
  # The quotient ring already has the modulus built in, so no additional relations needed
  M, p = quo(FQ, elem_type(FQ)[])
  return M
end

### Return an isomorphism with _as_quo_module(F)
@attr Any function _iso_with_quo_module(F::FreeMod{T}) where {T<:LaurentMPolyRingElem}
  M = _as_quo_module(F)
  R = base_ring(F)
  backend = _polyringquo(R)
  Q = codomain(backend)
  return hom(M, F, gens(F), MapFromFunc(Q, R, x -> preimage(backend, x)))
end

### For a free module F = R^r over Laurent polynomial ring R, this returns a lifting map 
# to the SubquoModule representation over the quotient ring.
@attr Any function _lifting_iso(F::FreeMod{T}) where {T<:LaurentMPolyRingElem}
  M = _as_quo_module(F)
  R = base_ring(F)
  backend = _polyringquo(R)
  function my_lift(v::FreeModElem{T}) where {T<:LaurentMPolyRingElem}
    parent(v) === F || error("element does not have the right parent")
    w = elem_type(M)[image(backend, a)*M[i] for (i, a) in coordinates(v)]
    iszero(length(w)) && return zero(M)
    return sum(w)
  end
  return my_lift
end

### Return the preimage of M under the canonical map from Laurent polynomial ring module
# to quotient ring module.
@attr Any function _quo_module(M::SubModuleOfFreeModule{T}) where {T<:LaurentMPolyRingElem}
  F = ambient_free_module(M)
  R = base_ring(F)
  backend = _polyringquo(R)
  FQ = _quo_module(F)
  v = elem_type(FQ)[_lifting_map(F)(g) for g in gens(M)]
  # No additional relations needed since the quotient ring already handles the Laurent relations
  MQ = SubModuleOfFreeModule(FQ, v)
  return MQ
end

### Return the SubquoModule representation for a SubquoModule over Laurent polynomial ring
@attr SubquoModule function _as_quo_module(M::SubquoModule{T}) where {T<:LaurentMPolyRingElem}
  F = ambient_free_module(M)
  R = base_ring(F)
  backend = _polyringquo(R)
  FQ = _quo_module(F)
  v = [_lifting_map(F)(g) for g in ambient_representatives_generators(M)]
  w_ext = elem_type(FQ)[_lifting_map(F)(g) for g in relations(M)]
  MQ = SubquoModule(FQ, v, w_ext)
  return MQ
end

@attr Any function _iso_with_quo_module(F::SubquoModule{T}) where {T<:LaurentMPolyRingElem}
  M = _as_quo_module(F)
  R = base_ring(F)
  backend = _polyringquo(R)
  Q = codomain(backend)
  return hom(M, F, gens(F), MapFromFunc(Q, R, x -> preimage(backend, x)))
end

@attr Any function _lifting_iso(F::SubquoModule{T}) where {T<:LaurentMPolyRingElem}
  M = _as_quo_module(F)
  R = base_ring(F)
  backend = _polyringquo(R)
  function my_lift(v::SubquoModuleElem{T}) where {T<:LaurentMPolyRingElem}
    parent(v) === F || error("element does not have the right parent")
    w = elem_type(M)[image(backend, a)*M[i] for (i, a) in coordinates(v)]
    iszero(length(w)) && return zero(M)
    return sum(w)
  end
  return my_lift
end

########################################################################
# Convenience function for solving linear systems                      #
########################################################################

@doc raw"""
    solve(A::MatElem{T}, b::MatElem{T}; side::Symbol = :left) where {T<:LaurentMPolyRingElem}

Solve the linear system `A * x = b` (if `side == :left`) or `x * A = b` (if `side == :right`)
over a Laurent polynomial ring.

Returns a solution `x` if one exists, or throws an error otherwise.

# Examples
```jldoctest
julia> R, (x, y) = laurent_polynomial_ring(QQ, [:x, :y]);

julia> A = matrix(R, 2, 2, [x, y, x^-1, y^-1]);

julia> b = matrix(R, 2, 1, [x + y, x^-1 + y^-1]);

julia> u = solve(A, b);

julia> A * u == b
true
```
"""
function solve(A::MatElem{T}, b::MatElem{T}; side::Symbol = :left) where {T<:LaurentMPolyRingElem}
  @req side == :left "Only side = :left is currently supported"
  @req nrows(A) == nrows(b) "Incompatible dimensions"
  
  R = base_ring(A)
  m, n = size(A)
  
  # Create free module and submodule from columns of A
  F = FreeMod(R, m)
  col_gens = [F([A[i, j] for i in 1:m]) for j in 1:n]
  M, _ = sub(F, col_gens)
  
  # For each column of b, find coordinates
  result_cols = Vector{Vector{T}}()
  for col in 1:ncols(b)
    b_vec = F([b[i, col] for i in 1:m])
    c = coordinates(b_vec, M)
    sol_col = zeros(R, n)
    for (i, val) in c
      sol_col[i] = val
    end
    push!(result_cols, sol_col)
  end
  
  return matrix(R, n, ncols(b), vcat(result_cols...))
end

@doc raw"""
    can_solve(A::MatElem{T}, b::MatElem{T}; side::Symbol = :left) where {T<:LaurentMPolyRingElem}

Check if the linear system `A * x = b` (if `side == :left`) has a solution over a Laurent polynomial ring.

Returns `true` if a solution exists, `false` otherwise.
"""
function can_solve(A::MatElem{T}, b::MatElem{T}; side::Symbol = :left) where {T<:LaurentMPolyRingElem}
  @req side == :left "Only side = :left is currently supported"
  @req nrows(A) == nrows(b) "Incompatible dimensions"
  
  R = base_ring(A)
  m, n = size(A)
  
  F = FreeMod(R, m)
  col_gens = [F([A[i, j] for i in 1:m]) for j in 1:n]
  M, _ = sub(F, col_gens)
  
  for col in 1:ncols(b)
    b_vec = F([b[i, col] for i in 1:m])
    if !(b_vec in M)
      return false
    end
  end
  return true
end

@doc raw"""
    can_solve_with_solution(A::MatElem{T}, b::MatElem{T}; side::Symbol = :left) where {T<:LaurentMPolyRingElem}

Check if the linear system `A * x = b` has a solution over a Laurent polynomial ring,
and return both the answer and a solution if one exists.

Returns a tuple `(solvable, solution)` where `solvable` is a boolean and `solution` is 
a matrix (which is only valid if `solvable` is `true`).

# Examples
```jldoctest
julia> R, (x, y) = laurent_polynomial_ring(QQ, [:x, :y]);

julia> A = matrix(R, 2, 2, [x, y, x^-1, y^-1]);

julia> b = matrix(R, 2, 1, [x + y, x^-1 + y^-1]);

julia> solvable, u = can_solve_with_solution(A, b);

julia> solvable
true

julia> A * u == b
true
```
"""
function can_solve_with_solution(A::MatElem{T}, b::MatElem{T}; side::Symbol = :left) where {T<:LaurentMPolyRingElem}
  @req side == :left "Only side = :left is currently supported"
  @req nrows(A) == nrows(b) "Incompatible dimensions"
  
  R = base_ring(A)
  m, n = size(A)
  
  F = FreeMod(R, m)
  col_gens = [F([A[i, j] for i in 1:m]) for j in 1:n]
  M, _ = sub(F, col_gens)
  
  result_cols = Vector{Vector{T}}()
  for col in 1:ncols(b)
    b_vec = F([b[i, col] for i in 1:m])
    if !(b_vec in M)
      return false, zero_matrix(R, n, ncols(b))
    end
    c = coordinates(b_vec, M)
    sol_col = zeros(R, n)
    for (i, val) in c
      sol_col[i] = val
    end
    push!(result_cols, sol_col)
  end
  
  return true, matrix(R, n, ncols(b), vcat(result_cols...))
end

